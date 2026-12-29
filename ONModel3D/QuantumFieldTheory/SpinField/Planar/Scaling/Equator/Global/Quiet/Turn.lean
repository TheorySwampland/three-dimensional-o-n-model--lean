module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Apron
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Turn.Middle
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Pass from a short straight cap to the measured middle of a
curved history. The two cutoffs are fixed before the mesh limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter MeasureTheory Real Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Geometry (angleWidth angleWidth_pos)
open Loop.Probe

variable {S : Finset Sweep.Site → ℝ} {ρ : ProbabilityMeasure ℝ} {t : ℕ → ℝ}
    {m : Shoulder.Form} {M T p : ℝ}

theorem turn (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hT : 0 ≤ T) (hp : 0 < p) (hn : Shoulder.Estimate S m p)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2)
    (h : ∀ a > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ w in 𝓝[>] (0:ℝ),
      ∀ᶠ i in atTop, Turn.reading S T a w (t i) ≤ ε)
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ π/2) (ε : ℝ) (hε : 0 < ε) :
    ∃ j : ℕ, ∀ᶠ i in atTop, ∀ n : ℕ,
      test ρ T n (t i) (fun R r => omitted S R r a j) ≤ ε := by
  obtain ⟨η,K,hη,_,hK⟩ := apron hs.submod he hs.site hp hn
  let A := 48 * angleWidth
  have hA : 0 < A := mul_pos (by norm_num) angleWidth_pos
  let δ := ε / (2*A)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : Tendsto (fun w : ℝ => 128*(w/2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0)).div_const 2).const_mul 128)
  have hcost := ((hsmall.rpow_const_nhds_zero hp).const_mul K).const_mul (1-cos a)⁻¹
  rw [mul_zero,mul_zero] at hcost
  have hw₀ : ∀ᶠ w in 𝓝[>] (0:ℝ), w ∈ Ioc 0 (1/512) :=
    Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨w,hw,hη',hc,hw'⟩ := (hw₀.and ((hsmall.eventually_le_const hη).and
      ((hcost.eventually_le_const hδ).and (h a ha δ hδ)))).exists
  obtain ⟨j,hj⟩ := Turn.index T hw.1
  refine ⟨j,?_⟩
  filter_upwards [hw'] with i hi n
  have hl := Turn.length_pos (t i) hw.1
  have hq : Turn.length (t i) w / exp (t i) ≤ 1/1024 := by
    rw [Turn.length_ratio]
    linarith only [hw.2]
  have hT : exp (t i) ≤ exp (t i+T) := exp_le_exp.mpr (le_add_of_nonneg_right hT)
  have hcharge := hK (exp_pos (t i)) hl hq (by rw [Turn.length_ratio]; exact hη') le_rfl hT
  rw [Turn.length_ratio] at hcharge
  refine (Turn.integral_test hs hρ ha ha' hw.1 j hj n (t i)).trans ?_
  rw [Turn.integral_price hs]
  have hpay := (mul_le_mul_of_nonneg_left
    ((Front.log_bill hs hl.le (t i) T).trans hcharge)
    (inv_nonneg.mpr (Front.speed_pos ha ha').le)).trans hc
  refine (mul_le_mul_of_nonneg_left (add_le_add hi hpay) hA.le).trans_eq ?_
  rw [← two_mul,← mul_assoc,mul_comm A]
  exact mul_div_cancel₀ _ (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
