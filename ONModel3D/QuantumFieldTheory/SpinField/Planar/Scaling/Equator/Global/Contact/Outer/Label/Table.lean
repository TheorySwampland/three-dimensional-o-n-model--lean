module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Joint

/-! The two marginals are taken before choosing the spectator label.
On each spectator slice the original law is dominated by both marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label

open Finset Redraw Matrix

variable {A B K L Z : Type} [Fintype A] [Fintype B] [Fintype Z]
    [DecidableEq K] [DecidableEq L] {P : Matrix (A × B) Z ℝ}

def left (P : Matrix (A × B) Z ℝ) (x : A) := ∑ z, ∑ y, P (x,y) z
def right (P : Matrix (A × B) Z ℝ) (y : B) := ∑ z, ∑ x, P (x,y) z

def table (a : A → K) (b : B → L) (P : Matrix (A × B) Z ℝ) : Matrix (K × L) Z ℝ :=
  .of fun k z => mass (Prod.map a b) (P.col z) k

omit [Fintype Z] in
theorem table_nonneg (a : A → K) (b : B → L) (hp : ∀ x z, 0 ≤ P x z) (k : K × L) (z : Z) :
    0 ≤ table a b P k z :=
  mass_nonneg (Prod.map a b) (fun x => hp x z) k

omit [Fintype A] in
theorem left_nonneg (hp : ∀ x z, 0 ≤ P x z) (x : A) : 0 ≤ left P x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp _ _

omit [Fintype B] in
theorem right_nonneg (hp : ∀ x z, 0 ≤ P x z) (y : B) : 0 ≤ right P y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp _ _

omit [Fintype A] in
theorem le_left (hp : ∀ x z, 0 ≤ P x z) (x : A × B) (z : Z) :
    P x z ≤ left P x.1 := by
  classical
  exact (single_le_sum (fun y _ => hp (x.1,y) z) (mem_univ x.2)).trans
    (single_le_sum (fun k _ => sum_nonneg fun y _ => hp (x.1,y) k) (mem_univ z))

omit [Fintype B] in
theorem le_right (hp : ∀ x z, 0 ≤ P x z) (x : A × B) (z : Z) :
    P x z ≤ right P x.2 := by
  classical
  exact (single_le_sum (fun y _ => hp (y,x.2) z) (mem_univ x.1)).trans
    (single_le_sum (fun k _ => sum_nonneg fun y _ => hp (y,x.2) k) (mem_univ z))

theorem factor (hp : ∀ x z, 0 ≤ P x z) (z : Z) (x : A × B) :
    P.col z x = left P x.1 * right P x.2 * (P x z / (left P x.1 * right P x.2)) := by
  by_cases hx : left P x.1 * right P x.2 = 0
  · have he : P x z = 0 := by
      exact le_antisymm ((mul_eq_zero.mp hx).elim
        (fun h => (le_left hp x z).trans_eq h)
        (fun h => (le_right hp x z).trans_eq h)) (hp x z)
    rw [Matrix.col_apply, he, zero_div, mul_zero]
  rw [Matrix.col_apply, mul_comm, div_mul_cancel₀ _ hx]

theorem active (a : A → K) (b : B → L) (hp : ∀ x z, 0 ≤ P x z)
    {k : K} {l : L} {z : Z} (hs : table a b P (k,l) z ≠ 0) :
    mass a (left P) k ≠ 0 ∧ mass b (right P) l ≠ 0 := by
  constructor
  · intro hn
    apply hs
    apply sum_eq_zero
    intro x hx
    have he := weight_eq_zero (left_nonneg hp) hn (congrArg Prod.fst (mem_fiber.mp hx))
    exact le_antisymm ((le_left hp x z).trans_eq he) (hp x z)
  · intro hn
    apply hs
    apply sum_eq_zero
    intro x hx
    have he := weight_eq_zero (right_nonneg hp) hn (congrArg Prod.snd (mem_fiber.mp hx))
    exact le_antisymm ((le_right hp x z).trans_eq he) (hp x z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label
end
