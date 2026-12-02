import Theorems.HobbyRice.A
import Theorems.HobbyRice.Lemmas.Pinkus
import Theorems.HobbyRice.Lemmas.Tucker

/-!
# Hobby–Rice theorem: proof (Euler)

Issue TuriMath/hobby-rice-theorem#1, assembly tracked in #6.

* Lemma 2 (`Lemmas/Tucker*.lean`): Tucker's lemma on a symmetric cell grid, fine-mesh sphere form.
* Lemma 3 (`Lemmas/BorsukUlam.lean`, `Lemmas/Tucker.lean`): `borsukUlam n`, the odd form of
  Borsuk–Ulam on `S^n`, proved from Tucker's lemma using uniform continuity on the compact sphere and a fine grid.
* Lemma 1 (`Lemmas/Pinkus.lean`): Pinkus's reduction, `statementA_of_borsukUlam`.
-/

namespace TuriMath.HobbyRice

/-- **Hobby–Rice theorem** (statement A). -/
theorem main : A.Statement := statementA_of_borsukUlam borsukUlam

end TuriMath.HobbyRice
