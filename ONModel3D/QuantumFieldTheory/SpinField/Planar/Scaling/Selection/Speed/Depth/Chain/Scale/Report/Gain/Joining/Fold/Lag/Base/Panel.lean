module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Peak
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One spatial envelope contains the marked support and each axis reference on every live rung, including the polynomial end of the range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base

open Filter Finset PowerSeries Reference WordJet
open Real (exp)
open scoped Classical Topology

variable {j K k i s h d n m : ℕ} {M D A₀ ε C₀ : ℝ}
open Network Critical

variable {κ : Type} {F : Flow.Frame κ} {B : ℕ}

def radius (B j : ℕ) : ℕ := ⌈exp (B*(j:ℝ))⌉₊

theorem covering (F : Flow.Frame κ) :
    ∃ B ≥ 10, ∀ᶠ j in atTop,
      ∀ i, Panel.distance F i j ≤ radius B j ∧ ∀ u, sites j (marks F i j u) ⊆ box (radius B j) := by
  let B := max 10 ⌈1+Real.log F.period⌉₊
  have hB : 2 ≤ (B:ℝ) := by exact_mod_cast (show 2 ≤ B from (by decide : 2 ≤ 10).trans
    (le_max_left ..))
  have hC : 1 + Real.log F.period ≤ B :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  refine ⟨B,le_max_left ..,?_⟩
  have ht : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (1+9*Panel.span F)] with j hh i
  have hq : j^2 ≤ radius B j := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow]
    refine le_trans ?_ (Nat.le_ceil _)
    have he := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp j)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) he 2).trans ?_
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by simpa using hB) (Nat.cast_nonneg _)
  have hL : Signal.limit (mesh F i j) (Panel.span F) ≤ radius B j := by
    have hp := Panel.span_pos F
    apply Nat.ceil_mono
    rw [add_div,div_self (mesh F i j).property.ne',div_eq_mul_inv]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Panel.mesh_upper F i j)
      (by positivity))).trans ?_
    have hs : 1+9*Panel.span F ≤ exp (j:ℝ) := hh.trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    refine le_trans (b := exp (j:ℝ)*F.period^j) ?_ ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (pow_pos F.period_pos _).le)
      rw [add_mul,one_mul]
      exact add_le_add (one_le_pow₀ F.period_gt.le) le_rfl
    rw [← Real.exp_log F.period_pos,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) j)]
  refine ⟨(Panel.distance_le F i j).trans hL,
    fun u => union_subset (Critical.Cut.box_subset hq) ?_⟩
  intro v hv
  obtain ⟨t,_,rfl⟩ := mem_image.mp hv
  exact Critical.Cut.box_subset hL (Panel.support_marks F i j u t).1

theorem distance_val (F : Flow.Frame κ) (i j : ℕ) :
    Panel.distance F i j = ⌊F.ends.unit.val*(Axis.scale F i j).val⌋₊ := by
  rw [Panel.distance,div_eq_mul_inv]
  rfl

theorem distance_eventually (F : Flow.Frame κ) (hK : 1 ≤ K) (D : ℕ) :
    ∀ᶠ j in atTop, ∀ i, Band.Live F K j i → D ≤ Panel.distance F i j := by
  have ht : Tendsto (fun j : ℕ => F.ends.unit.val*(j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop F.ends.unit.property
  filter_upwards [ht.eventually_ge_atTop D,eventually_ge_atTop 1] with j hd hj i hi
  rw [distance_val]
  exact Nat.le_floor (hd.trans (mul_le_mul_of_nonneg_left
    ((le_self_pow₀ (Nat.one_le_cast.mpr hj) (by omega)).trans hi.2)
    F.ends.unit.property.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base
end
