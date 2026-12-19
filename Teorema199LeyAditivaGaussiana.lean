import Mathlib.Tactic.Ring

/-!
# Teorema #199 del Índice Maestro de MILO (`gp_add`) — Extracto Formal Puro

Fuente original en MILO:
`FORMAL_N3/Codigo01_MILO661_Bloque1_Mod7_Normas_Barrera.lean` (líneas 30–52).

Enunciado:
Sobre cualquier anillo conmutativo `R`, el producto gaussiano
`gm (z₁, z₂) (w₁, w₂) = (z₁ w₁ - z₂ w₂, z₁ w₂ + z₂ w₁)` y las potencias iteradas
`gp z 0 = (1, 0)`, `gp z (n + 1) = gm (gp z n) z` satisfacen la ley aditiva de exponentes:
`gp z (a + b) = gm (gp z a) (gp z b)` para todo `z : G R` y todo `a, b : ℕ`.
-/

namespace MILO.Teorema199

abbrev G (R : Type*) := R × R

def gm {R : Type*} [CommRing R] (z w : G R) : G R :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gc {R : Type*} [CommRing R] (z : G R) : G R := (z.1, -z.2)
def gn {R : Type*} [CommRing R] (z : G R) : G R := (-z.1, -z.2)

def gp {R : Type*} [CommRing R] (z : G R) : Nat → G R
  | 0 => (1, 0)
  | n + 1 => gm (gp z n) z

theorem gm_assoc {R : Type*} [CommRing R] (x y z : G R) :
    gm (gm x y) z = gm x (gm y z) := by
  apply Prod.ext <;> simp [gm] <;> ring

/-- **Teorema #199 de MILO (`gp_add`):** ley aditiva de exponentes en `G R`. -/
theorem gp_add {R : Type*} [CommRing R] (z : G R) (a b : Nat) :
    gp z (a + b) = gm (gp z a) (gp z b) := by
  induction b with
  | zero => simp [gp, gm]
  | succ b ih =>
    change gm (gp z (a + b)) z = gm (gp z a) (gm (gp z b) z)
    rw [ih, gm_assoc]

#print axioms gm_assoc
#print axioms gp_add

end MILO.Teorema199
