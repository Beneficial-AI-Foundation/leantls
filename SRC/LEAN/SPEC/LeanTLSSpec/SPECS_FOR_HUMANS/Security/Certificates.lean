import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Security: Certificates

How the client decides whether a website's certificate is genuine and really names the site it
connected to.
-/

namespace LeanTLSSpec

open LeanTLS LeanTLS.X509 in
/--PRIMARY SPEC
A wildcard certificate name such as *.example.com never matches the bare parent name example.com.
-/
def matchLabels_wild_not_parent : Prop :=
  ∀ (ps : List String),
    matchLabels ("*" :: ps) ps = false

open LeanTLS LeanTLS.X509 in
/--PRIMARY SPEC
A wildcard on a top-level domain alone, such as *.com, matches no site name at all.
-/
def matchLabels_wild_tld : Prop :=
  ∀ (tld : String) (hs : List String),
    matchLabels ["*", tld] hs = false

end LeanTLSSpec
