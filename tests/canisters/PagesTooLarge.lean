/-
A page that no query can answer with. Without its headers it would be small enough.
-/
import IC
open IC IC.Http

@[get "/"] def home : Response := (Response.text ("".pushn 'x' 3_129_000)).header "x-long" ("".pushn 'x' 17_000)

export_canister
