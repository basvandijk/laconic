/-
A program that runs in the browser, and has one page for all addresses. Links to all of them are right.
-/
import IC
open IC.Http

namespace Tests.PagesApp

@[get "/*"] def app : Response := html!"<!DOCTYPE html><title>App</title><script src='/app.js'></script><a href='/'>Home</a> <a href='/about'>About</a>
<form method='post' action='/things'><button>Add</button></form>"
@[get "/app.js"] def script : Response := .text "…" (type := "text/javascript")

/-- warning: `Tests.PagesApp.app` has a form for `POST /things`, which no function answers

Note: This linter can be disabled with `set_option linter.pages false` -/
#guard_msgs in
export_canister

-- The interface has the methods that gateways call.
/-- info: // A request of a browser.
type Request = record {
  method : text;
  // The path, and what comes after a `?`.
  url : text;
  headers : vec record { text; text };
  body : blob;
};
// What the methods `http_request` and `http_request_update` answer.
type Reply = record {
  status_code : nat16;
  headers : vec record { text; text };
  body : blob;
  // The gateway shall call `http_request_update` with the same request, and take that answer.
  upgrade : opt bool;
};
service : {
  // The method `http_request`.
  http_request : (request : Request) -> (Reply) query;
  // The method `http_request_update`.
  http_request_update : (request : Request) -> (Reply);
} -/
#guard_msgs in
#candid

end Tests.PagesApp
