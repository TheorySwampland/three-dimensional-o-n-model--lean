module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Cut

/-! Move clipping through the update in the same finite free
cube. The comparison error is controlled by one unconditioned
moment of the raw reading in that cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Infrared.Panel.White
open Equator.Window
open Contact (project transport project_continuous)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {b : Length.Band} {r n R : ℕ} {W : Ω → ℝ} {x o : Site}

theorem prediction_error (b : Length.Band) (hn : 1 ≤ n)
    {V W : Ω → ℝ} (hv : Continuous V) (hw : Continuous W) :
    |prediction b W n - prediction b V n| ≤ lpNorm (W-V) 2 (cube b n).toMeasure := by
  let μ := (cube b n).toMeasure
  let D := box (n-1)
  have hw' := (project_continuous b D hw).abs.integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have hv' := (project_continuous b D hv).abs.integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have hsub : Continuous (W-V) := hw.sub hv
  have hi := hsub.abs.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have h₂ : MemLp (W-V) 2 μ := hsub.memLp_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ σ, |(W-V) σ| ∂μ := by
      rw [prediction,prediction,← integral_sub hw' hv',(updates b hn).integral hi]
      refine abs_integral_le_integral_abs.trans (integral_mono (hw'.sub hv').abs
        ((updates b hn).integrable hi) fun σ => ?_)
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      change |(project b D W - project b D V) σ| ≤ _
      rw [← project_sub b D hw hv]
      exact abs_integral_le_integral_abs
    _ = lpNorm (W-V) 1 μ := by
      rw [lpNorm_one_eq_integral_norm hsub.aestronglyMeasurable]
      simp only [Real.norm_eq_abs]
    _ ≤ _ := ENNReal.toReal_mono h₂.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ENNReal) ≤ 2))

theorem prediction_cut (b : Length.Band) (hn : 1 ≤ n) (hw : Continuous W)
    {p : ℕ} (hp : 1 ≤ p) {M A : ℝ} (hM : 0 < M)
    (hA : lpNorm W (2*p : ℕ) (cube b n).toMeasure ≤ A) :
    prediction b (Transfer.cut M W) n ≤ (prediction b W n + A^p/M^(p-1)) / M := by
  have hh := (prediction_error b hn (Plate.Lattice.continuous_clip M hw) hw).trans
    (Transfer.clip_error hw hp hM hA)
  have hh' : prediction b (Plate.Lattice.clip M W) n ≤
      prediction b W n + A^p/M^(p-1) := by
    linarith only [(abs_le.mp hh).1]
  refine le_trans ?_ (div_le_div_of_nonneg_right hh' hM.le)
  simp only [prediction,Transfer.cut,project,integral_div,abs_div,abs_of_pos hM,le_refl]

theorem clipped_wall (ht : Current.BoundedTwist) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {b : Length.Band} {W : Ω → ℝ} {r R p : ℕ} {M A q U : ℝ},
      1 ≤ r → Continuous W → DependsOn W (box r : Set Site) → 1 ≤ p → 0 < M →
      (∀ n : ℕ, 2*r ≤ n → n ≤ R →
        lpNorm W (2*p : ℕ) (cube b n).toMeasure ≤ A ∧
        prediction b W n ≤ M * (U * ((r:ℝ)/n)^q) ∧
        A^p/M^(p-1) ≤ M * ((r:ℝ)/n)^q) →
      Transfer.Wall b (Transfer.cut M W) q (D*(U+1)) r R := by
  obtain ⟨D,hD,hd⟩ := off_center ht
  refine ⟨D,hD,?_⟩
  intro b W r R p M A q U hr hw hs hp hM hall n o x hn hR hx
  have hv : Continuous (Transfer.cut M W) := (Plate.Lattice.continuous_clip M hw).div_const M
  have hd' : DependsOn (Transfer.cut M W) (box r : Set Site) :=
    fun _ _ he => congrArg (fun t => max (-M) (min M t) / M) (hs he)
  obtain ⟨hA,hU,hE⟩ := hall n hn hR
  have h₁ := prediction_cut b (by omega : 1 ≤ n) hw hp hM hA
  have h₂ := h₁.trans (div_le_div_of_nonneg_right (add_le_add hU hE) hM.le)
  refine (hd b hr hn hx hv hd').trans
    ((mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hD)).trans_eq ?_)
  rw [← mul_add,mul_div_cancel_left₀ _ hM.ne']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume
