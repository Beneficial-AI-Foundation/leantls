import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Security: Browser links

Links followed by the browser cannot point above the top folder of a website.
-/

namespace LeanTLSSpec

open LeanBrowse in
/--PRIMARY SPEC
After the browser tidies up a link's path, no ".." (go up one folder) part is left, as long as there
was none in the part already tidied. So a link can never climb above the top folder of a website.
-/
def removeDots_no_dotdot : Prop :=
  ∀ (segs acc : List String) (h : ".." ∉ acc),
    ".." ∉ removeDots segs acc

open LeanBrowse in
/--PRIMARY SPEC
After the browser tidies up a link's path, no "." (this folder) part is left, as long as there was
none in the part already tidied.
-/
def removeDots_no_dot : Prop :=
  ∀ (segs acc : List String) (h : "." ∉ acc),
    "." ∉ removeDots segs acc

end LeanTLSSpec
