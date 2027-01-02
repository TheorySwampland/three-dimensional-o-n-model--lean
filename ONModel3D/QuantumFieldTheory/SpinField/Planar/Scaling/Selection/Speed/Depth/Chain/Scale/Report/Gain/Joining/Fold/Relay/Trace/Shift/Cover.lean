module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fit every live scale of the wider visit inside a box indexed by the original depth. This includes scales just above the polynomial entrance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift

open Filter Finset Network Reference Critical Lag Lag.Panel
open Meet (window PositiveScale)
open Actual.Ancestor.Shift.Scale (radius)
open Real (exp)
open scoped Classical Topology

variable {κ : Type} (F : Flow.Frame κ) {l : Filter ℕ} {j : ℕ → ℕ} {c : ℕ}

theorem cover (hc : 1 ≤ c) (hj : Tendsto j l atTop) (D : ℕ) :
    ∃ b : ℕ, ∀ᶠ s in l, ∀ i, Band.Live F 1 (c*j s) i →
      let n := radius (cellScale j) b s
      (c*j s)^2 ≤ n ∧ D ≤ Lag.Panel.distance F i (c*j s) ∧ Lag.Panel.distance F i (c*j s) ≤ n ∧
      ∀ k, sites (c*j s) (marks F i (c*j s) k) ⊆ box n := by
  obtain ⟨B,hB,hb⟩ := Lag.Base.covering F
  have hc' : Tendsto (fun s => c*j s) l atTop :=
    tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_left _ hc) hj
  refine ⟨2*(B*c),?_⟩
  filter_upwards [hj.eventually_ge_atTop 2,hc'.eventually hb,
    hc'.eventually (Lag.Base.distance_eventually F le_rfl D)] with s hs he hd i hi
  intro n
  have hx : Lag.Base.radius B (c*j s) ≤ n := by
    apply Nat.ceil_mono
    rw [Real.exp_le_exp,cell_log,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    have ht : (2:ℝ) ≤ j s := by exact_mod_cast hs
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (B:ℝ)*c by positivity)]
  have h₂ : (2:ℝ) ≤ B := by exact_mod_cast (show 2 ≤ B by omega)
  have hw : (c*j s)^2 ≤ Lag.Base.radius B (c*j s) := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow]
    refine le_trans ?_ (Nat.le_ceil _)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) 2).trans ?_
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by simpa using h₂) (Nat.cast_nonneg _)
  exact ⟨hw.trans hx,hd _ hi,((he i).1.trans hx),
    fun k => ((he i).2 k).trans (Critical.Cut.box_subset hx)⟩

theorem volume_bound (c : ℕ) (hj : Tendsto j l atTop) :
    ∃ L : ℕ, ∀ᶠ s in l, ∀ i : ℕ,
      |Lag.volume F i (c*j s)| ≤ exp ((L:ℝ)*j s) * |Lag.volume F 0 (j s)| := by
  obtain ⟨T,_,hT⟩ := ((period_bounded F hj).pow c).pow 3
  refine ⟨⌈T⌉₊,?_⟩
  filter_upwards [hT,(cell_positive hj).large] with s hs ht i
  have hw : 1 ≤ |Lag.volume F 0 (j s)| := by
    rw [Axis.volume_scale,Band.scale_div,pow_zero,div_one]
    exact (one_le_pow₀ (one_le_pow₀ F.period_gt.le)).trans (le_abs_self _)
  refine (volume_upper F i _).trans (le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le hw))
  rw [Nat.mul_comm c,pow_mul]
  exact hs.2.trans (Real.exp_le_exp.mpr (mul_le_mul (Nat.le_ceil _)
    (by rw [cell_log]; exact sub_le_self _ zero_le_one) (zero_le_one.trans ht) (Nat.cast_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift
end
