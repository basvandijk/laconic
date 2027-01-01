//! Writes `examples.txt`: random requests, responses and hash trees, and what DFINITY's libraries say of them. `Responses.lean` asks Laconic the same.
//!
//!     cargo run --release > examples.txt
//!
//! Each line is a value in JSON. One with a `tree` is for the lines after it: their responses are sent with this tree. `accepted` is what
//! `verify_request_response_pair` says, with which gateways check responses. The certificates are from a subnet that exists only here.

use base64::{prelude::BASE64_STANDARD, Engine};
use ic_certification::hash_tree::{empty, fork, label, leaf, pruned, HashTree, HashTreeNode};
use ic_http_certification::cel::DefaultRequestCertification;
use ic_http_certification::{request_hash, response_hash, DefaultResponseCertification, HttpRequest, HttpResponse, Method, StatusCode};
use ic_representation_independent_hash::hash;
use ic_response_verification::verify_request_response_pair;
use ic_verify_bls_signature::PrivateKey;
use rand::{rngs::StdRng, seq::SliceRandom, Rng, SeedableRng};
use serde::Serialize;
use std::collections::BTreeMap;

type Tree = HashTree<Vec<u8>>;
type Labels = Vec<Vec<u8>>;

/// What is in a tree, by labels. Below the last of them there is an empty leaf.
#[derive(Default)]
struct Node(BTreeMap<Vec<u8>, Node>);

impl Node {
    fn insert(&mut self, labels: &[Vec<u8>]) {
        if let [first, rest @ ..] = labels {
            self.0.entry(first.clone()).or_default().insert(rest)
        }
    }

    /// A tree with these labels. Its forks are anywhere.
    fn tree(&self, rng: &mut StdRng) -> Tree {
        fn join(mut trees: Vec<Tree>, rng: &mut StdRng) -> Tree {
            if trees.len() == 1 {
                return trees.remove(0);
            }
            let right = trees.split_off(rng.gen_range(1..trees.len()));
            fork(join(trees, rng), join(right, rng))
        }
        if self.0.is_empty() {
            return leaf(vec![]);
        }
        let trees = self.0.iter().map(|(l, node)| label(l.clone(), node.tree(rng))).collect();
        join(trees, rng)
    }
}

/// Puts hashes in the place of some parts, but not of what is at the labels in `keep`.
fn prune(node: &HashTreeNode<Vec<u8>>, chance: f64, keep: Option<&[Vec<u8>]>, rng: &mut StdRng) -> Tree {
    fn has(node: &HashTreeNode<Vec<u8>>, x: &[u8]) -> bool {
        match node {
            HashTreeNode::Fork(both) => has(&both.0, x) || has(&both.1, x),
            HashTreeNode::Labeled(l, _) => l.as_bytes() == x,
            _ => false,
        }
    }
    let keep = keep.filter(|labels| labels.first().map_or(true, |first| has(node, first)));
    if keep.is_none() && rng.gen_bool(chance) {
        return pruned(node.digest());
    }
    match node {
        HashTreeNode::Fork(both) => fork(prune(&both.0, chance, keep, rng), prune(&both.1, chance, keep, rng)),
        HashTreeNode::Labeled(l, below) => label(l.as_bytes().to_vec(), prune(below, chance, keep.map(|k| k.get(1..).unwrap_or(&[])), rng)),
        HashTreeNode::Leaf(x) => leaf(x.clone()),
        HashTreeNode::Pruned(x) => pruned(*x),
        HashTreeNode::Empty() => empty(),
    }
}

/// The parts of a path. An empty one at the end stands for a `/` there.
fn any_path(rng: &mut StdRng) -> Vec<String> {
    let names = ["a", "b", "ab", "c d", "ü", "users", "index.html", "%", "a+b"];
    let mut path: Vec<String> = (0..rng.gen_range(0..4)).map(|_| names.choose(rng).unwrap().to_string()).collect();
    if path.is_empty() || rng.gen_ratio(1, 4) {
        path.push(String::new());
    }
    path
}

/// A path in an address, in one of many spellings.
fn spell(path: &[String], rng: &mut StdRng) -> String {
    let mut url = String::new();
    for part in path {
        url += if rng.gen_ratio(1, 20) { "//" } else { "/" };
        for c in part.bytes() {
            url += &match c {
                b'a'..=b'z' | b'.' if rng.gen_ratio(9, 10) => (c as char).to_string(),
                _ if rng.gen() => format!("%{c:02x}"),
                _ => format!("%{c:02X}"),
            };
        }
    }
    url
}

fn any_query(rng: &mut StdRng) -> String {
    let fields = ["q", "Q", "q=", "q=1", "q=a+b", "Q=2", "x=%C3%BC", "x%20y=1", "page=2", "=", "q=a=b", "%71=3", ""];
    let fields: Vec<&str> = (0..rng.gen_range(1..4)).map(|_| *fields.choose(rng).unwrap()).collect();
    "?".to_string() + &fields.join("&")
}

/// What the header says that a proof covers. `Everything` has the names of those parameters behind the `?` that count.
#[derive(Clone)]
enum Covered {
    Everything(Vec<&'static str>),
    Response,
    Nothing,
}

impl Covered {
    fn any(rng: &mut StdRng) -> Covered {
        match rng.gen_range(0..8) {
            0 => Covered::Response,
            1 => Covered::Nothing,
            _ => Covered::Everything(["q", "x", "page"].into_iter().filter(|_| rng.gen_ratio(1, 3)).collect()),
        }
    }

    /// Laconic writes only the first kind, and writes it like this.
    fn expression(&self) -> String {
        let response = "response_certification:ResponseCertification{response_header_exclusions:ResponseHeaderList{headers:[]}}";
        let inside = match self {
            Covered::Everything(names) => {
                let names: Vec<String> = names.iter().map(|n| format!("\"{n}\"")).collect();
                let request = format!("RequestCertification{{certified_request_headers:[],certified_query_parameters:[{}]}}", names.join(","));
                format!("certification:Certification{{request_certification:{request},{response}}}")
            }
            Covered::Response => format!("certification:Certification{{no_request_certification:Empty{{}},{response}}}"),
            Covered::Nothing => "no_certification:Empty{}".to_string(),
        };
        format!("default_certification(ValidationArgs{{{inside}}})")
    }
}

/// A request, and the response to it.
#[derive(Clone)]
struct Visit {
    path: Vec<String>,
    url: String,
    method: &'static str,
    sent: &'static str,
    status: u16,
    headers: Vec<(&'static str, &'static str)>,
    body: String,
    covered: Covered,
}

impl Visit {
    fn any(path: Vec<String>, rng: &mut StdRng) -> Visit {
        let names = ["content-type", "Set-Cookie", "X-A", "x-a", "Location", "ETag", "ic-certificate", "IC-CertificateExpression"];
        let values = ["", "a", "ü", "text/html; charset=utf-8", "a=1; Path=/"];
        Visit {
            url: spell(&path, rng) + &if rng.gen() { any_query(rng) } else { String::new() },
            path,
            method: ["GET", "GET", "GET", "HEAD", "POST"].choose(rng).unwrap(),
            sent: if rng.gen_ratio(1, 6) { "x=1" } else { "" },
            status: *[200, 200, 200, 303, 404, 500].choose(rng).unwrap(),
            headers: (0..rng.gen_range(0..4)).map(|_| (*names.choose(rng).unwrap(), *values.choose(rng).unwrap())).collect(),
            body: format!("page {}", rng.gen_range(0..1000)),
            covered: Covered::any(rng),
        }
    }

    fn request(&self) -> HttpRequest<'static> {
        HttpRequest::builder().with_method(Method::from_bytes(self.method.as_bytes()).unwrap()).with_url(&self.url).with_body(self.sent.as_bytes()).build()
    }

    fn response(&self, certificate: Option<String>) -> HttpResponse<'static> {
        // Laconic leaves out headers of a page that are called like those of the proof.
        let own = self.headers.iter().filter(|(name, _)| !name.to_lowercase().starts_with("ic-certificate"));
        let mut headers: Vec<(String, String)> = own.map(|(name, value)| (name.to_string(), value.to_string())).collect();
        headers.push(("IC-CertificateExpression".to_string(), self.covered.expression()));
        headers.extend(certificate.map(|c| ("IC-Certificate".to_string(), c)));
        HttpResponse::builder().with_status_code(StatusCode::from_u16(self.status).unwrap()).with_headers(headers).with_body(self.body.clone().into_bytes()).build()
    }

    fn request_hash(&self, names: &[&'static str]) -> [u8; 32] {
        request_hash(&self.request(), &DefaultRequestCertification::new(vec![], names.to_vec())).unwrap()
    }

    fn response_hash(&self) -> [u8; 32] {
        response_hash(&self.response(None), &DefaultResponseCertification::response_header_exclusions(vec![]), None)
    }

    /// The labels below those of its place.
    fn hashes(&self) -> Labels {
        let expression = hash(self.covered.expression().as_bytes()).to_vec();
        match &self.covered {
            Covered::Everything(names) => vec![expression, self.request_hash(names).to_vec(), self.response_hash().to_vec()],
            Covered::Response => vec![expression, vec![], self.response_hash().to_vec()],
            Covered::Nothing => vec![expression],
        }
    }

    /// The parts of its path, as the function that checks a response divides it.
    fn parts(&self) -> Vec<String> {
        let path = self.request().get_path().unwrap();
        let mut parts: Vec<String> = path.split('/').filter(|part| !part.is_empty()).map(|part| part.to_string()).collect();
        if path.ends_with('/') {
            parts.push(String::new());
        }
        parts
    }
}

const CANISTER: &[u8] = b"a canister";
const NOW: u128 = 1_800_000_000_000_000_000;

#[derive(Serialize)]
struct Certificate {
    tree: Tree,
    #[serde(with = "serde_bytes")]
    signature: Vec<u8>,
}

/// The header with a proof, for which a subnet with this key has signed the tree.
fn certificate(key: &PrivateKey, whole: &Tree, tree: &Tree, labels: &[String]) -> String {
    let mut time = vec![];
    let mut rest = NOW;
    while rest >= 128 {
        time.push(rest as u8 | 128);
        rest >>= 7;
    }
    time.push(rest as u8);
    let root = label(b"http_expr".to_vec(), whole.clone()).digest().to_vec();
    let state: Tree = fork(label(b"canister".to_vec(), label(CANISTER.to_vec(), label(b"certified_data".to_vec(), leaf(root)))), label(b"time".to_vec(), leaf(time)));
    let signature = key.sign(&[b"\x0Dic-state-root".as_slice(), &state.digest()].concat()).serialize().to_vec();
    let field = |name: &str, bytes: Vec<u8>| format!("{name}=:{}:", BASE64_STANDARD.encode(bytes));
    let cbor = |bytes: Result<Vec<u8>, _>| -> Vec<u8> { [vec![0xd9, 0xd9, 0xf7], bytes.unwrap()].concat() };
    let place: Vec<&str> = ["http_expr"].into_iter().chain(labels.iter().map(|l| l.as_str())).collect();
    let tree: Tree = label(b"http_expr".to_vec(), tree.clone());
    let fields = [
        field("certificate", cbor(serde_cbor::to_vec(&Certificate { tree: state, signature }))),
        field("tree", cbor(serde_cbor::to_vec(&tree))),
        field("expr_path", cbor(serde_cbor::to_vec(&place))),
    ];
    fields.join(", ") + ", version=2"
}

#[derive(Serialize)]
struct Example<'a> {
    method: &'a str,
    url: &'a str,
    sent: &'a str,
    parts: Vec<String>,
    status: u16,
    headers: &'a [(&'a str, &'a str)],
    body: &'a str,
    covered: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    parameters: Option<&'a [&'a str]>,
    /// The hashes of the expression, the request and the response
    hashes: Vec<String>,
    labels: &'a [String],
    accepted: bool,
}

fn main() {
    let rng = &mut StdRng::seed_from_u64(1);
    let key = PrivateKey::random(rng);
    let der = b"\x30\x81\x82\x30\x1d\x06\x0d\x2b\x06\x01\x04\x01\x82\xdc\x7c\x05\x03\x01\x02\x01\x06\x0c\x2b\x06\x01\x04\x01\x82\xdc\x7c\x05\x03\x02\x01\x03\x61\x00";
    let public = [der.as_slice(), &key.public_key().serialize()].concat();
    let mut accepted = [0, 0];
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    for _ in 0..30 {
        // A few pages, and entries without a page
        let (mut site, mut pages) = (Node::default(), vec![]);
        for _ in 0..rng.gen_range(2..9) {
            let mut labels = any_path(rng);
            let visit = if rng.gen_ratio(1, 3) {
                let mut path = any_path(rng);
                // Laconic has no entries for all paths behind a slash. Gateways ask whether there is one, and would take it as well.
                if rng.gen_ratio(3, 4) {
                    labels.retain(|part| !part.is_empty());
                }
                path.splice(0..0, labels.clone());
                labels.push("<*>".to_string());
                Visit::any(path, rng)
            } else {
                let path = labels.clone();
                labels.push("<$>".to_string());
                Visit::any(path, rng)
            };
            let bytes: Labels = labels.iter().map(|l| l.clone().into_bytes()).collect();
            if rng.gen_ratio(1, 6) {
                site.insert(&bytes);
            } else {
                let all = [bytes, visit.hashes()].concat();
                site.insert(&all);
                pages.push((labels, visit, all));
            }
        }
        if pages.is_empty() {
            continue;
        }
        let whole = site.tree(rng);
        for _ in 0..2 {
            let keep = &pages.choose(rng).unwrap().2;
            let tree = match rng.gen_range(0..4) {
                0 => whole.clone(),
                1 => prune(whole.as_ref(), 0.05, None, rng),
                _ => prune(whole.as_ref(), 0.15, Some(keep), rng),
            };
            println!("{}", serde_json::json!({ "tree": hex::encode(serde_cbor::to_vec(&tree).unwrap()) }));
            for _ in 0..6 {
                let (mut labels, mut visit, _) = pages.choose(rng).unwrap().clone();
                let other = &pages.choose(rng).unwrap().1;
                match rng.gen_range(0..14) {
                    0 => labels = pages.choose(rng).unwrap().0.clone(),
                    1 => labels = [any_path(rng), vec![["<$>", "<*>"].choose(rng).unwrap().to_string()]].concat(),
                    2 => visit.url = other.url.clone(),
                    3 => visit.url = spell(&any_path(rng), rng),
                    4 => visit.url = spell(&visit.path, rng) + &any_query(rng),
                    5 => visit.method = other.method,
                    6 => visit.sent = other.sent,
                    7 => visit.status = other.status,
                    8 => visit.headers = other.headers.clone(),
                    9 => visit.body = other.body.clone(),
                    10 => visit.covered = Covered::any(rng),
                    _ => {}
                }
                let response = visit.response(Some(certificate(&key, &whole, &tree, &labels)));
                let result = verify_request_response_pair(visit.request(), response, CANISTER, NOW, 300_000_000_000, &public, 2);
                accepted[result.is_ok() as usize] += 1;
                if let Err(e) = &result {
                    let text = format!("{e:?}");
                    *reasons.entry(text.chars().take_while(|c| c.is_alphanumeric()).collect()).or_default() += 1;
                }
                let (covered, names) = match &visit.covered {
                    Covered::Everything(names) => ("everything", Some(names.as_slice())),
                    Covered::Response => ("response", None),
                    Covered::Nothing => ("nothing", None),
                };
                let hashes = [hash(visit.covered.expression().as_bytes()), visit.request_hash(names.unwrap_or(&[])), visit.response_hash()];
                let example = Example {
                    method: visit.method,
                    url: &visit.url,
                    sent: visit.sent,
                    parts: visit.parts(),
                    status: visit.status,
                    headers: &visit.headers,
                    body: &visit.body,
                    covered,
                    parameters: names,
                    hashes: hashes.iter().map(hex::encode).collect(),
                    labels: &labels,
                    accepted: result.is_ok(),
                };
                println!("{}", serde_json::to_string(&example).unwrap());
            }
        }
    }
    eprintln!("{} accepted, {} refused: {reasons:?}", accepted[1], accepted[0]);
}
