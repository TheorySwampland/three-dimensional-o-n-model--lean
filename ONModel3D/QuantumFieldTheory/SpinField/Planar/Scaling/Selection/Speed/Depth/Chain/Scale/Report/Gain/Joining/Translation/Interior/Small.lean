module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pay the sparse real Taylor coefficients by a small circle on the central analytic comparison and its finite-order error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology
open Real (exp)
open Metric
open Finset hiding expect

variable {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A}
    {s t : ℝ} {P : ℕ → Test A → ℂ → ℂ}

theorem Consistent.small (h : Consistent P T t) (hp : Guide P s)
    (p k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ n : ℕ, 8*n ≤ m → ∀ r ≤ k, ∀ {f : Test A}, Fits (window n) p r f →
      |jet ((T m).mean ∅ f) r| ≤ exp (ε*m) := by
  obtain ⟨M,C,hm,hc,he⟩ := hp.sparse p
  obtain ⟨B,b,hb,hu⟩ := h.close p k
  let R := min (min 1 (s/2)) (ε/2/C)
  have hr : 0 < R := lt_min (lt_min one_pos (half_pos hp.positive)) (div_pos (half_pos hε) hc)
  have hs : R < s := lt_of_le_of_lt ((min_le_left ..).trans (min_le_right ..)) (half_lt_self hp.positive)
  have h₁ : R ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have h₂ : C * R ≤ ε/2 := (le_div_iff₀' hc).mp (min_le_right ..)
  filter_upwards [he,hu,absorb (half_lt_self hε) (|B|+M/R^k)]
    with m hn hw hh n hnm r hr' f hf
  have ha := hw n hnm r hr' hf
  obtain ⟨V,hV,hc',hf⟩ := hf
  obtain ⟨hd,hy⟩ := hn n hnm hV (by omega) hf
  have h₃ := abs_add_le (jet ((T m).mean ∅ f) r - jet (P m f) r) (jet (P m f) r)
  rw [sub_add_cancel] at h₃
  refine h₃.trans (le_trans ?_ hh)
  rw [add_mul]
  refine add_le_add (ha.trans (mul_le_mul (le_abs_self _) ?_ (Real.exp_pos _).le (abs_nonneg _)))
    (jet_cap hd hr hs h₁ hm ?_ (Real.exp_pos _).le r hr')
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  intro z hz
  refine (hy z (sphere_subset_ball hs hz)).trans ?_
  rw [show ‖z‖ = R by simpa [Metric.mem_sphere] using hz]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior
end
