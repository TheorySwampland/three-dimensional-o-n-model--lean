module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Turn.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Definition

/-! Bound the middle truncation for a genuine circular tube. The
only local boundary estimate is on straight frames with a single step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Turn

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.ArcLoop
open Front
open UniqueCFT.Geometry (angleWidth angleWidth_pos Observed)
open Arm.Slot.Step.Jump (Bound)

variable {T a w M C D : ℝ} {S : Finset Sweep.Site → ℝ} {ρ : ProbabilityMeasure ℝ}
    {t : ℕ → ℝ}

theorem paid (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hC : 0 < C) (hD : 0 < D) (h : Bound S C D)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (hT : 0 ≤ T)
    (ha : 0 < a) (ha' : a ≤ π/2) (hw : 0 < w) (hw' : w ≤ 1/512)
    (j : ℕ) (hl : 24 * exp T * Loop.arc (j+5) ≤ w) (n : ℕ) (s : ℝ) :
    test ρ T n s (fun R r => omitted S R r a j) ≤ 48 * angleWidth *
      (reading S T a w s + (1-cos a)⁻¹ * ((256*C + 1440*M*D^2) * (w/2))) := by
  have hv := length_pos s hw
  have hu : length s w / exp s ≤ 1/1024 := by
    rw [length_ratio]
    linarith only [hw']
  have hq := h.apron hs.submod he hs.site hC hD (exp_pos s) hv hu le_rfl
    (exp_le_exp.mpr (le_add_of_nonneg_right hT))
  rw [length_ratio] at hq
  refine (integral_test hs hρ ha ha' hw j hl n s).trans ?_
  rw [integral_price hs]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((log_bill hs hv.le s T).trans hq) (inv_nonneg.mpr (speed_pos ha ha').le)))
      (mul_nonneg (by norm_num) angleWidth_pos.le)

theorem index (T : ℝ) (hw : 0 < w) : ∃ j : ℕ, 24*exp T*Loop.arc (j+5) ≤ w := by
  have ht := (arc_tendsto.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat 5)
  have hv := ht.const_mul (24*exp T)
  rw [mul_zero] at hv
  exact (hv.eventually_le_const hw).exists

/-- Arbitrarily small straight arms suffice, with the length chosen
after the angular cutoff and before sending the mesh to zero. -/
def Quiet (S : Finset Sweep.Site → ℝ) (T : ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ a, 0 < a → a ≤ π/2 → ∀ ε > (0:ℝ), ∃ w ∈ Ioc 0 ε,
    ∀ᶠ i in atTop, reading S T a w (t i) ≤ ε

theorem middle (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hC : 0 < C) (hD : 0 < D) (h : Bound S C D)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (hT : 0 ≤ T) (hq : Quiet S T t) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ε > (0:ℝ), ∃ j : ℕ, ∀ᶠ i in atTop, ∀ n : ℕ,
      test ρ T n (t i) (fun R r => omitted S R r a j) ≤ ε := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos pi_pos))] with a h₁ h₂ ε hε
  have ha : 0 < a := h₁
  have ha' : a ≤ π/2 := (show a < π/2 from h₂).le
  have hv := speed_pos ha ha'
  have hm : 0 ≤ M := (abs_nonneg _).trans (hs.site 0 ∅)
  let K := 256*C + 1440*M*D^2
  let B := 48 * angleWidth
  let A := B * (1+(1-cos a)⁻¹ * (K/2))
  have hK : 0 ≤ K := by unfold K; positivity
  have hB : 0 < B := mul_pos (by norm_num) angleWidth_pos
  have hA : 0 < A := by unfold A; positivity
  let δ := min (ε/A) (1/512)
  obtain ⟨w,hw,hw'⟩ := hq a ha ha' δ (by unfold δ; positivity)
  obtain ⟨j,hj⟩ := index T hw.1
  refine ⟨j,?_⟩
  filter_upwards [hw'] with i hi n
  refine (paid hs he hC hD h hρ hT ha ha' hw.1 (hw.2.trans (min_le_right ..)) j hj n _).trans ?_
  have ht : A * δ ≤ ε := (le_div_iff₀' hA).mp (min_le_left ..)
  apply le_trans _ ht
  have hf : A * δ = B * (δ + (1-cos a)⁻¹ * (K * (δ/2))) := by unfold A; ring
  rw [hf]
  exact mul_le_mul_of_nonneg_left (add_le_add hi (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw.2 zero_le_two) hK)
      (inv_nonneg.mpr hv.le))) hB.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Turn
end
