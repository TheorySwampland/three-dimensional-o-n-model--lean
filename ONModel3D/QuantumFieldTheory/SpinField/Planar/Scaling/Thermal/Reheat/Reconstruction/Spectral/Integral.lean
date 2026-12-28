module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Positive

/-! A positive extension controls the integral of each nonnegative
mode by testing compact energy strips. The integral against its
representing measure is a limit of the same compact readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral

open Filter MeasureTheory
open Finsupp (linearCombination single)
open Crossing (Sector)
open scoped Topology CompactlySupported

variable {g : Sector} {e : ℝ} {ι : Type}
  {w : ι → region g e → ℝ} {p : ι → ℝ}
  {Λ : C_c(region g e, ℝ) →ₚ[ℝ] ℝ}

def Compatible (w : ι → region g e → ℝ) (p : ι → ℝ)
    (Λ : C_c(region g e, ℝ) →ₚ[ℝ] ℝ) : Prop :=
  ∀ (c : ι →₀ ℝ) (f : C_c(region g e, ℝ)),
    (∀ x, 0 ≤ linearCombination ℝ w c x + f x) →
    0 ≤ linearCombination ℝ p c + Λ f

def trim (n : ℕ) {f : region g e → ℝ} (hc : Continuous f) : C_c(region g e, ℝ) where
  toFun x := cut n x * f x
  continuous_toFun := (cut_continuous _).mul hc
  hasCompactSupport' := (cut_support _).mul_right

theorem trim_apply (n : ℕ) {f : region g e → ℝ} (hc : Continuous f) (x : region g e) :
    trim n hc x = cut n x * f x := rfl

theorem Compatible.integrable (h : Compatible w p Λ) (i : ι)
    (hi : Continuous (w i)) (hp : ∀ x, 0 ≤ w i x) :
    Integrable (w i) (RealRMK.rieszMeasure Λ) := by
  refine (strip_cover _).integrable_of_integral_bounded_of_nonneg_ae (p i)
    (fun k => hi.continuousOn.integrableOn_compact (compact_strip g e k))
    (Eventually.of_forall hp) (Eventually.of_forall fun k => ?_)
  have hn : ∀ x, 0 ≤ trim k hi x := fun x => mul_nonneg (cut_nonneg k x) (hp x)
  have ht := h (single i 1) (-(trim k hi)) (fun x => by
    rw [Finsupp.linearCombination_single,one_smul]
    change 0 ≤ w i x + -(cut k x * w i x)
    rw [← sub_eq_add_neg]
    exact sub_nonneg.mpr (mul_le_of_le_one_left (hp x) (cut_le k x)))
  rw [Finsupp.linearCombination_single,one_smul,map_neg,← sub_eq_add_neg] at ht
  calc
    _ = ∫ x in strip g e k, trim k hi x ∂RealRMK.rieszMeasure Λ :=
      setIntegral_congr_fun (compact_strip _ _ _).measurableSet fun x hx => by
        rw [trim_apply,cut_eq hx,one_mul]
    _ ≤ ∫ x, trim k hi x ∂RealRMK.rieszMeasure Λ :=
      setIntegral_le_integral (trim k hi).integrable (Eventually.of_forall hn)
    _ = Λ (trim k hi) := RealRMK.integral_rieszMeasure _ _
    _ ≤ p i := sub_nonneg.mp ht

theorem Compatible.control (h : Compatible w p Λ) (i : ι) (f : C_c(region g e, ℝ))
    (c : ι →₀ ℝ) (hb : ∀ x, |w i x - f x| ≤ linearCombination ℝ w c x) :
    |p i - Λ f| ≤ linearCombination ℝ p c := by
  have hl := h (c + single i 1) (-f) (fun x => by
    rw [map_add,Finsupp.linearCombination_single,one_smul]
    change 0 ≤ linearCombination ℝ w c x + w i x + -(f x)
    linarith only [(abs_le.mp (hb x)).1])
  have hu := h (c - single i 1) f (fun x => by
    rw [map_sub,Finsupp.linearCombination_single,one_smul]
    change 0 ≤ linearCombination ℝ w c x - w i x + f x
    linarith only [(abs_le.mp (hb x)).2])
  rw [map_add,Finsupp.linearCombination_single,one_smul,map_neg] at hl
  rw [map_sub,Finsupp.linearCombination_single,one_smul] at hu
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

theorem trim_tendsto {f : region g e → ℝ} (hc : Continuous f)
    (hi : Integrable f (RealRMK.rieszMeasure Λ)) :
    Tendsto (fun n => Λ (trim n hc)) atTop
      (𝓝 (∫ x, f x ∂RealRMK.rieszMeasure Λ)) := by
  simp_rw [← RealRMK.integral_rieszMeasure]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun n => (trim n hc).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_) hi.norm
    (Eventually.of_forall fun x => ?_)
  · rw [trim_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (cut_nonneg n x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_le n x)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |x.val.1|] with n hn
    rw [trim_apply,cut_eq (show x ∈ strip g e n from hn),one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral
end
