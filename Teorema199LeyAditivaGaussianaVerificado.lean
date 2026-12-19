import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Teorema #199 de MILO (`gp_add`) — Verificación Estructural Completa

Este módulo certifica el Teorema #199 (`gp_add`) junto con sus motores estructurales:
1. Estructura algebraica de `G R` (`gm_comm`, `gp_mul`, `gp_gm_distrib`, `gc_gp`).
2. Norma cuadrática multiplicativa `gnorm_gm` y ley de potencias `gnorm_gp`.
3. Puente de reducción periódica (`gp_mul_period`, `gp_mod_period`) e instanciación exacta en
   `ZMod 7` (período 4) y `ZMod 191` (período 16) para la familia `L = 5^a · 17 · 661`.
4. Necesidad de la hipótesis de conmutatividad mediante contraejemplo explícito en
   `Matrix (Fin 2) (Fin 2) ℤ`.
5. Testigos aritméticos exactos sobre `π₅ = (1, 2)` y Teorema Maestro unificado.
-/

namespace MILO.Teorema199Verificado

abbrev G (R : Type*) := R × R

def gm {R : Type*} [CommRing R] (z w : G R) : G R :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gc {R : Type*} [CommRing R] (z : G R) : G R := (z.1, -z.2)
def gn {R : Type*} [CommRing R] (z : G R) : G R := (-z.1, -z.2)
def gnorm {R : Type*} [CommRing R] (z : G R) : R := z.1 ^ 2 + z.2 ^ 2

def gp {R : Type*} [CommRing R] (z : G R) : Nat → G R
  | 0 => (1, 0)
  | n + 1 => gm (gp z n) z

theorem gm_assoc {R : Type*} [CommRing R] (x y z : G R) :
    gm (gm x y) z = gm x (gm y z) := by
  apply Prod.ext <;> simp [gm] <;> ring

theorem gm_comm {R : Type*} [CommRing R] (x y : G R) :
    gm x y = gm y x := by
  apply Prod.ext <;> simp [gm] <;> ring

/-- **Teorema #199 de MILO (`gp_add`):** ley aditiva de exponentes en `G R`. -/
theorem gp_add {R : Type*} [CommRing R] (z : G R) (a b : Nat) :
    gp z (a + b) = gm (gp z a) (gp z b) := by
  induction b with
  | zero => simp [gp, gm]
  | succ b ih =>
    change gm (gp z (a + b)) z = gm (gp z a) (gm (gp z b) z)
    rw [ih, gm_assoc]

/-! ### Motor 1 — Ley multiplicativa de exponentes, distributividad y conjugación -/

theorem gp_mul {R : Type*} [CommRing R] (z : G R) (a b : Nat) :
    gp z (a * b) = gp (gp z a) b := by
  induction b with
  | zero => simp [gp]
  | succ b ih =>
    rw [Nat.mul_succ, gp_add, ih]
    rfl

theorem gp_gm_distrib {R : Type*} [CommRing R] (z w : G R) (n : Nat) :
    gp (gm z w) n = gm (gp z n) (gp w n) := by
  induction n with
  | zero => simp [gp, gm]
  | succ n ih =>
    change gm (gp (gm z w) n) (gm z w) = gm (gm (gp z n) z) (gm (gp w n) w)
    rw [ih]
    apply Prod.ext <;> simp [gm] <;> ring

theorem gc_gm {R : Type*} [CommRing R] (z w : G R) :
    gc (gm z w) = gm (gc z) (gc w) := by
  apply Prod.ext
  · simp [gc, gm]
  · simp [gc, gm]; ring

theorem gc_gp {R : Type*} [CommRing R] (z : G R) (n : Nat) :
    gc (gp z n) = gp (gc z) n := by
  induction n with
  | zero => simp [gp, gc]
  | succ n ih =>
    change gc (gm (gp z n) z) = gm (gp (gc z) n) (gc z)
    rw [gc_gm, ih]

/-! ### Motor 2 — Norma cuadrática multiplicativa y ley de potencias -/

theorem gnorm_gm {R : Type*} [CommRing R] (z w : G R) :
    gnorm (gm z w) = gnorm z * gnorm w := by
  simp [gnorm, gm]
  ring

theorem gnorm_gp {R : Type*} [CommRing R] (z : G R) (n : Nat) :
    gnorm (gp z n) = (gnorm z) ^ n := by
  induction n with
  | zero => simp [gp, gnorm]
  | succ n ih =>
    change gnorm (gm (gp z n) z) = (gnorm z) ^ (n + 1)
    rw [gnorm_gm, ih, pow_succ]

/-! ### Motor 3 — Puente de periodicidad modular e instanciación en `ZMod 7` y `ZMod 191` -/

theorem gp_mul_period {R : Type*} [CommRing R] (z : G R)
    (T n : Nat) (hT : gp z T = (1, 0)) :
    gp z (T * n) = (1, 0) := by
  induction n with
  | zero => simp [gp]
  | succ n ih =>
    rw [Nat.mul_succ, gp_add, ih, hT]
    simp [gm]

theorem gp_mod_period {R : Type*} [CommRing R] (z : G R)
    (T n : Nat) (hT : gp z T = (1, 0)) :
    gp z n = gp z (n % T) := by
  calc
    gp z n = gp z (n % T + T * (n / T)) :=
      congrArg (gp z) (Nat.mod_add_div n T).symm
    _ = gm (gp z (n % T)) (gp z (T * (n / T))) := gp_add z _ _
    _ = gp z (n % T) := by rw [gp_mul_period z T (n / T) hT]; simp [gm]

def h5_7 : G (ZMod 7) := (0, 1)
def h5_191 : G (ZMod 191) := (15, 106)

theorem normalizacion_y_periodos_5_17_661 :
    gm h5_7 (25, 0) = gp (1, 2) 4 ∧
    gp h5_7 2 = (-1, 0) ∧
    gp h5_7 4 = (1, 0) ∧
    gm h5_191 (25, 0) = gp (1, 2) 4 ∧
    gp h5_191 8 = (-1, 0) ∧
    gp h5_191 16 = (1, 0) := by
  decide

theorem reduccion_periodica_fases_5 (a : Nat) :
    gp h5_7 a = gp h5_7 (a % 4) ∧
    gp h5_191 a = gp h5_191 (a % 16) := by
  exact ⟨gp_mod_period h5_7 4 a normalizacion_y_periodos_5_17_661.2.2.1,
         gp_mod_period h5_191 16 a normalizacion_y_periodos_5_17_661.2.2.2.2.2⟩

theorem reduccion_signo_fases_5 (a : Nat) :
    (gp h5_7 a = gp h5_7 (a % 2) ∨ gp h5_7 a = gn (gp h5_7 (a % 2))) ∧
    (gp h5_191 a = gp h5_191 (a % 8) ∨ gp h5_191 a = gn (gp h5_191 (a % 8))) := by
  constructor
  · rw [(reduccion_periodica_fases_5 a).1]
    have h : a % 4 = a % 2 ∨ a % 4 = a % 2 + 2 := by omega
    rcases h with h | h
    · exact Or.inl (congrArg (gp h5_7) h)
    · right
      rw [h, gp_add, normalizacion_y_periodos_5_17_661.2.1]
      apply Prod.ext <;> simp [gm, gn]
  · rw [(reduccion_periodica_fases_5 a).2]
    have h : a % 16 = a % 8 ∨ a % 16 = a % 8 + 8 := by omega
    rcases h with h | h
    · exact Or.inl (congrArg (gp h5_191) h)
    · right
      rw [h, gp_add, normalizacion_y_periodos_5_17_661.2.2.2.2.1]
      apply Prod.ext <;> simp [gm, gn]

/-! ### Motor 4 — Necesidad de la hipótesis de conmutatividad (contraejemplo en `M₂(ℤ)`) -/

def matX : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if i = 0 then 1 else if j = 1 then 1 else 0

def matY : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if j = 0 then 1 else if i = 1 then 1 else 0

theorem necesidad_conmutatividad_matricial :
    matX * matY ≠ matY * matX ∧
    (matX * matY) ^ 2 ≠ matX ^ 2 * matY ^ 2 := by
  decide

/-! ### Motor 5 — Testigos aritméticos exactos sobre `π₅ = (1, 2)` -/

theorem testigos_aritmeticos_pi5 :
    gp ((1, 2) : G ℤ) 4 = (-7, -24) ∧
    gp ((1, 2) : G ℤ) 5 = (41, -38) ∧
    gp ((1, 2) : G ℤ) 8 = (-527, 336) ∧
    gnorm (gp ((1, 2) : G ℤ) 4) = 625 ∧
    gnorm (gp ((1, 2) : G ℤ) 8) = 390625 := by
  decide

/-! ### Teorema Maestro — Integración completa del Teorema #199 -/

theorem teorema_199_maestro :
    (∀ {R : Type} [CommRing R] (z : G R) (a b : Nat),
      gp z (a + b) = gm (gp z a) (gp z b)) ∧
    (∀ {R : Type} [CommRing R] (z : G R) (a b : Nat),
      gp z (a * b) = gp (gp z a) b) ∧
    (∀ {R : Type} [CommRing R] (z : G R) (n : Nat),
      gnorm (gp z n) = (gnorm z) ^ n) ∧
    (∀ a : Nat, gp h5_7 a = gp h5_7 (a % 4) ∧ gp h5_191 a = gp h5_191 (a % 16)) ∧
    ((matX * matY) ^ 2 ≠ matX ^ 2 * matY ^ 2) := by
  refine ⟨fun z a b => gp_add z a b,
          fun z a b => gp_mul z a b,
          fun z n => gnorm_gp z n,
          reduccion_periodica_fases_5,
          necesidad_conmutatividad_matricial.2⟩

#print axioms gp_add
#print axioms gp_mul
#print axioms gp_gm_distrib
#print axioms gc_gp
#print axioms gnorm_gp
#print axioms gp_mod_period
#print axioms normalizacion_y_periodos_5_17_661
#print axioms reduccion_periodica_fases_5
#print axioms reduccion_signo_fases_5
#print axioms necesidad_conmutatividad_matricial
#print axioms testigos_aritmeticos_pi5
#print axioms teorema_199_maestro

end MILO.Teorema199Verificado
