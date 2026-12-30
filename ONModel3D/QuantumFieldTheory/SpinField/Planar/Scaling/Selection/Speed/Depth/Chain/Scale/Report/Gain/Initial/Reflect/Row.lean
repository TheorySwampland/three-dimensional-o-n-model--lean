module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Shift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The unaltered local ratio transfers a marginal bound to
the other law, without a likelihood check on the entire sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference Carrier StatisticalMechanics
open Meet.Reading (project fiber)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Nonempty A] [MeasurableSpace A] {p q : Letters A} {m n R : ℕ}
    {θ D : ℝ}

/-- Every local comparison used by the trial stays within the given log cost. -/
def Within (p q : Letters A) (m n : ℕ) (θ : ℝ) (x : Word A R) : Prop :=
  ∀ i ∈ box n, |Real.log (entries p (box m) (slice i m x) /
    entries q (box m) (slice i m x))| ≤ θ

theorem Within.swap {x : Word A R} (h : Within p q m n θ x) : Within q p m n θ x := by
  intro i hi
  rw [← inv_div, Real.log_inv, abs_neg]
  exact h i hi

variable [Fintype A] [MeasurableSingletonClass A]

theorem slice_mass (h : Homogeneous p) {i : Site} (hi : move i (box m) ⊆ box R)
    (y : Word A m) :
    ∑ x with slice i m x = y, entries p (box R) x = entries p (box m) y := by
  let e := moveIndex i (box m)
  let z : ↥(move i (box m)) → A := y ∘ e.symm
  have hz : z ∘ e = y := funext fun j => congrArg y (e.symm_apply_apply j)
  have he (x : Word A R) : slice i m x = y ↔ project hi x = z := by
    rw [slice_energy_word hi]
    change project hi x ∘ e = y ↔ _
    constructor
    · intro hxy
      funext j
      obtain ⟨j, rfl⟩ := e.surjective j
      exact congrFun (hxy.trans hz.symm) j
    intro hx
    rwa [hx]
  calc
    _ = ∑ x with project hi x = z, entries p (box R) x :=
      sum_congr (filter_congr fun x _ => he x) fun _ _ => rfl
    _ = entries p (move i (box m)) z := fiber p.toMeasure hi z
    _ = _ := (translated_entries h i (box m) z).trans (congrArg _ hz)

/-- The left sample has the locally required density bound under
the second law, with one exponential cost. -/
theorem local_rows (hP : Homogeneous p)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hroom : n + m ≤ R) (hD : 0 ≤ D) {ξ : Word A R → Word A R → ℝ}
    (hleft : ∀ x, ∑ z, ξ x z ≤ D * entries p (box R) x)
    (hgood : ∀ x z, ξ x z ≠ 0 → Within p q m n θ x) :
    LocalRows q m n (D * Real.exp θ) ξ := by
  intro i hi y
  by_cases hy : |Real.log (entries p (box m) y / entries q (box m) y)| ≤ θ
  · have hratio : entries p (box m) y ≤ Real.exp θ * entries q (box m) y := by
      rw [← div_le_iff₀ (hq _ y), ← Real.log_le_iff_le_exp (div_pos (hp _ y) (hq _ y))]
      exact (le_abs_self _).trans hy
    have hsub : move i (box m) ⊆ box R :=
      fun _ he => Critical.Cut.box_subset hroom (translated_box_mem hi he)
    refine (sum_le_sum fun x _ => hleft x).trans ?_
    rw [← mul_sum, slice_mass hP hsub, mul_assoc]
    exact mul_le_mul_of_nonneg_left hratio hD
  have hz (x : Word A R) (hx : slice i m x = y) (z : Word A R) : ξ x z = 0 := by
    by_contra hn
    exact hy (hx ▸ hgood x z hn i hi)
  have he : ∑ x with slice i m x = y, ∑ z, ξ x z = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun z _ => hz x (mem_filter.mp hx).2 z
  rw [he]
  exact mul_nonneg (mul_nonneg hD (Real.exp_pos _).le) (hq _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
