module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Ghost
import Mathlib.Tactic

/-! Integrating out the uniform reference sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open FixedCenter.Large.Sign (energy load unit switch unit_sq unit_mul spread)

/-- Express every sign relative to the ghost. The first factor is independent of all readings. -/
def relative (I : Type) : (Option I → ℤˣ) ≃ ℤˣ × (I → ℤˣ) where
  toFun ε := (ε none, fun i => ε (some i) * ε none)
  invFun p := fun o => Option.casesOn o p.1 (fun i => p.2 i * p.1⁻¹)
  left_inv ε := by
    funext i
    cases i
    · rfl
    exact mul_inv_cancel_right _ _
  right_inv p := by
    refine Prod.ext rfl ?_
    funext i
    exact inv_mul_cancel_right _ _

def project (y : Option I → ℝ) : I → ℝ := fun i => y (some i) * y none

theorem project_switch (x : I → ℝ) (ε : Option I → ℤˣ) :
    project (switch ε (extend x)) = switch ((relative I ε).2) x := by
  funext i
  simp only [project, switch, extend, relative, Equiv.coe_fn_mk, unit_mul]
  ring

variable [Fintype I]

theorem ghost_energy (A : I → I → ℝ) (c : I → ℝ) (y : Option I → ℝ) (hy : y none ^ 2 = 1) :
    energy (ghost A c) y = energy A (project y) + load c (project y) := by
  have e (i j : I) : project y i * project y j = y (some i) * y (some j) := by
    unfold project
    linear_combination y (some i) * y (some j) * hy
  simp only [energy, load, Fintype.sum_option, ghost, zero_mul, zero_add, Finset.sum_add_distrib, e]
  have h (i : I) : y none * y (some i) = project y i := mul_comm _ _
  simp only [h]
  unfold project
  ring

variable [DecidableEq I]

theorem relative_average (A : I → I → ℝ) (c : I → ℝ) (F : (I → ℝ) → ℝ) (x : I → ℝ) :
    Wick.average (ghost A c) (fun y => F (project y)) (extend x) =
      spread (fun y => F y * Real.exp (energy A y + load c y)) x := by
  let G := fun δ => F (switch δ x) * Real.exp (energy A (switch δ x) + load c (switch δ x))
  have h (ε : Option I → ℤˣ) : switch ε (extend x) none ^ 2 = 1 := by
    simp [switch, extend]
  have hsum : (∑ ε, G (relative I ε).2) = (Fintype.card ℤˣ : ℝ) * ∑ δ, G δ := by
    rw [Equiv.sum_comp (relative I) (fun p => G p.2), Fintype.sum_prod_type]
    simp
  rw [FixedCenter.Large.Sign.average_eq]
  simp only [spread, ghost_energy _ _ _ (h _), project_switch]
  change _ * (∑ ε, G (relative I ε).2) = _ * (∑ δ, G δ)
  rw [hsum, Fintype.card_congr (relative I), Fintype.card_prod, Nat.cast_mul]
  have hu : (Fintype.card ℤˣ : ℝ) ≠ 0 := by positivity
  field_simp

theorem mass_eq (A : I → I → ℝ) (c x : I → ℝ) :
    mass A c x = spread (fun y => Real.exp (energy A y + load c y)) x := by
  simpa only [mass, Wick.partition, one_mul] using relative_average A c (fun _ => 1) x

theorem first_spread (A : I → I → ℝ) (c : I → ℝ) (i : I) (x : I → ℝ) :
    first A c i x = spread (fun y => y i * Real.exp (energy A y + load c y)) x :=
  relative_average A c (fun y => y i) x

theorem pair_spread (A : I → I → ℝ) (c : I → ℝ) (i j : I) (x : I → ℝ) :
    Wick.pair (ghost A c) (some i) (some j) (extend x) =
      spread (fun y => y i * y j * Real.exp (energy A y + load c y)) x := by
  refine Eq.trans ?_ (relative_average A c (fun y => y i * y j) x)
  have h (ε : Option I → ℤˣ) : Wick.signed ε (extend x) none ^ 2 = 1 := by
    simpa only [Wick.signed, extend, mul_one, sq] using Wick.sq_sign ε none
  unfold Wick.pair Wick.average
  congr 1
  refine Finset.sum_congr rfl fun ε _ => ?_
  simp only [project]
  rw [mul_mul_mul_comm _ (Wick.signed ε (extend x) none), ← sq, h, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
