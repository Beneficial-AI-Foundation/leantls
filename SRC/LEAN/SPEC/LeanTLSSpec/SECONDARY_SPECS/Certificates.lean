import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Secondary specs: Certificates

Specs that the proof of another spec uses (see `SPEC/DEPENDENCIES.md`). They are proved and checked
like the others, but are not listed on their own in `specs.csv`.
-/

namespace LeanTLSSpec

open LeanTLS LeanTLS.X509 in
/--SECONDARY SPEC
A wildcard certificate name such as *.example.com only matches a site name with exactly one more
part in front: www.example.com, but not a.b.example.com.
-/
def matchLabels_wild_one : Prop :=
  ∀ (ps hs : List String) (h : matchLabels ("*" :: ps) hs = true),
    hs.length = ps.length + 1

end LeanTLSSpec
