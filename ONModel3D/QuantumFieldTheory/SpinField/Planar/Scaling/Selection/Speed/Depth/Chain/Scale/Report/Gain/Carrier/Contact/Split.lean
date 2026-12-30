module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Image
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Swap
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two functions of the spins of a word of letters, one near the origin
and one far away. Given all letters their covariance is small. The
inner function is averaged over the spins of a large box, and seen from
outside this average is almost constant. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal ProbabilityTheory RealInnerProductSpace
local notation "Ω" => SpinConfiguration 2
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (region)

variable {ν : ProbabilityMeasure Ω}

theorem integral_affine {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {f g h : X → ℝ} (hf : Integrable f π) (hg : Integrable g π) (hh : Integrable h π) (a b c d : ℝ) :
    (∫ x, (a*f x + b*g x + c*h x + d) ∂π) = a*(∫ x, f x ∂π) + b*(∫ x, g x ∂π) + c*(∫ x, h x ∂π) + d := by
  have h₁ := hf.const_mul a
  have h₂ := hg.const_mul b
  have h₃ := hh.const_mul c
  have e₁ : (∫ x, (a*f x + b*g x + c*h x + d) ∂π) = (∫ x, (a*f x + b*g x + c*h x) ∂π) + ∫ _x, d ∂π :=
    integral_add ((h₁.add h₂).add h₃) (integrable_const d)
  have e₂ : (∫ x, (a*f x + b*g x + c*h x) ∂π) = (∫ x, (a*f x + b*g x) ∂π) + ∫ x, c*h x ∂π :=
    integral_add (h₁.add h₂) h₃
  have e₃ : (∫ x, (a*f x + b*g x) ∂π) = (∫ x, a*f x ∂π) + ∫ x, b*g x ∂π := integral_add h₁ h₂
  rw [e₁,e₂,e₃,integral_const_mul,integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]

private theorem square_mean {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {g : X → ℝ} {B : ℝ} (hg : Test g B) : (∫ x, g x ∂π)^2 ≤ ∫ x, g x^2 ∂π := by
  have hi : Integrable g π := Integrable.of_bound hg.1.aestronglyMeasurable B (.of_forall hg.2)
  have hj : Integrable (fun x => g x^2) π := Integrable.of_bound (hg.1.pow_const 2).aestronglyMeasurable
    (B^2) (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg.2 x) 2)
  let c := ∫ x, g x ∂π
  have h : 0 ≤ ∫ x, (g x - c)^2 ∂π := integral_nonneg fun x => sq_nonneg _
  have he : (∫ x, (g x - c)^2 ∂π) = (∫ x, g x^2 ∂π) - c^2 := by
    have h₁ : (fun x => (g x - c)^2) = fun x => 1*g x^2 + (-2*c)*g x + 0*g x + c^2 := funext fun x => by ring
    rw [h₁,integral_affine hj hi hi]
    change _ = _
    ring
  rw [he] at h
  linarith only [h]

/-- Centring under one law, for a function which varies little. -/
private theorem centre_bound {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {R Z S G : X → ℝ} {B T μ : ℝ} (hR : Test R B) (hZ : Test Z B) (hS : Test S B) (hG : Test G B)
    (hT : 0 < T) (hμ : 0 < μ) (h : ∀ x y, |R x - R y| ≤ T*(Z x + Z y) + (S x + S y)/T) :
    |∫ x, (R x - ∫ y, R y ∂π)*G x ∂π| ≤ 2*T*μ*(∫ x, Z x^2 ∂π) + (2*T/μ+2/T)*(∫ x, G x^2 ∂π) +
      2/T*∫ x, S x^2 ∂π := by
  have hi {g : X → ℝ} (hg : Test g B) : Integrable g π :=
    Integrable.of_bound hg.1.aestronglyMeasurable B (.of_forall hg.2)
  have hj {g : X → ℝ} (hg : Test g B) : Integrable (fun x => g x^2) π :=
    Integrable.of_bound (hg.1.pow_const 2).aestronglyMeasurable (B^2) (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg.2 x) 2)
  let z := ∫ x, Z x ∂π
  let s := ∫ x, S x ∂π
  have h₁ (x : X) : |R x - ∫ y, R y ∂π| ≤ T*(Z x + z) + (S x + s)/T := by
    have he : R x - ∫ y, R y ∂π = ∫ y, (R x - R y) ∂π := by
      rw [integral_sub (integrable_const _) (hi hR),integral_const,probReal_univ,one_smul]
    have hd : Integrable (fun y => T*(Z x + Z y) + (S x + S y)/T) π :=
      (((integrable_const _).add (hi hZ)).const_mul T).add (((integrable_const _).add (hi hS)).div_const T)
    rw [he]
    refine (abs_integral_le_integral_abs).trans ((integral_mono ((integrable_const _).sub (hi hR)).abs
      hd (h x)).trans_eq ?_)
    have h₁ : (fun y => T*(Z x + Z y) + (S x + S y)/T) =
        fun y => T*Z y + 1/T*S y + 0*S y + (T*Z x + S x/T) := funext fun y => by ring
    rw [h₁,integral_affine (hi hZ) (hi hS) (hi hS)]
    ring
  have hy {a b t : ℝ} (ht : 0 < t) : |a| * |b| ≤ t*a^2 + b^2/t := by
    have h₂ := two_mul_le_add_sq (Real.sqrt t*|a|) (|b|/Real.sqrt t)
    have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have h₃ : 2*(Real.sqrt t*|a|)*(|b|/Real.sqrt t) = 2*(|a| * |b|) := by field_simp
    rw [h₃,mul_pow,div_pow,Real.sq_sqrt ht.le,sq_abs,sq_abs] at h₂
    have h₄ : 0 ≤ |a| * |b| := by positivity
    linarith only [h₂,h₄]
  have hz : z^2 ≤ ∫ x, Z x^2 ∂π := square_mean hZ
  have hs : s^2 ≤ ∫ x, S x^2 ∂π := square_mean hS
  have h₂ (x : X) : |(R x - ∫ y, R y ∂π)*G x| ≤ T*μ*(Z x^2 + z^2) + (2*T/μ+2/T)*G x^2 +
      1/T*(S x^2 + s^2) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right ((h₁ x).trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (le_abs_self _) (le_abs_self _)) hT.le) (div_le_div_of_nonneg_right
        (add_le_add (le_abs_self _) (le_abs_self _)) hT.le))) (abs_nonneg _)).trans ?_
    have k₁ := mul_le_mul_of_nonneg_left (add_le_add (hy (a := Z x) (b := G x) hμ)
      (hy (a := z) (b := G x) hμ)) hT.le
    have k₂ := mul_le_mul_of_nonneg_left (add_le_add (hy (a := S x) (b := G x) one_pos)
      (hy (a := s) (b := G x) one_pos)) (one_div_pos.mpr hT).le
    calc
      _ = T*(|Z x| * |G x| + |z| * |G x|) + 1/T*(|S x| * |G x| + |s| * |G x|) := by ring
      _ ≤ _ := add_le_add k₁ k₂
      _ = _ := by ring
  have hd : Integrable (fun x => T*μ*(Z x^2 + z^2) + (2*T/μ+2/T)*G x^2 + 1/T*(S x^2 + s^2)) π :=
    ((((hj hZ).add (integrable_const _)).const_mul _).add ((hj hG).const_mul _)).add
      (((hj hS).add (integrable_const _)).const_mul _)
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _)
    hd (.of_forall h₂)).trans ?_)
  have he : (fun x => T*μ*(Z x^2 + z^2) + (2*T/μ+2/T)*G x^2 + 1/T*(S x^2 + s^2)) =
      fun x => T*μ*Z x^2 + (2*T/μ+2/T)*G x^2 + 1/T*S x^2 + (T*μ*z^2 + 1/T*s^2) := funext fun x => by ring
  rw [he,integral_affine (hj hZ) (hj hG) (hj hS)]
  have k₁ := mul_le_mul_of_nonneg_left hz (mul_pos hT hμ).le
  have k₂ := mul_le_mul_of_nonneg_left hs (one_div_pos.mpr hT).le
  calc
    _ ≤ T*μ*((∫ x, Z x^2 ∂π) + ∫ x, Z x^2 ∂π) + (2*T/μ+2/T)*(∫ x, G x^2 ∂π) +
        1/T*((∫ x, S x^2 ∂π) + ∫ x, S x^2 ∂π) := by linarith only [k₁,k₂]
    _ = _ := by ring

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {L n m : ℕ} {P : Sensor A 0 L}

/-- One word of letters. The outer function does not see the spins of U. -/
theorem word_split (hν : IsFreeBoundaryState betaChi ν) (y : Word A n) {U : Finset Site}
    {F G Z : Ω → ℝ} {B T μ : ℝ} (hF : Test F B)
    (hF' : DependsOn F (region 0 L (box m) : Set Site)) (hG : Test G B)
    (hG' : ∀ σ τ : Ω, (∀ x ∉ region 0 L U, σ x = τ x) → G σ = G τ) (hZ : Test Z B)
    (hZ₀ : ∀ σ, 0 ≤ Z σ) (hT : 0 < T) (hμ : 0 < μ)
    (h : ∀ (σ τ : Ω) (f : Ω → ℝ), Test f 1 → DependsOn f (region 0 L (box m) : Set Site) →
      |(∫ ξ, f ξ ∂(resample P y U σ).toMeasure) - ∫ ξ, f ξ ∂(resample P y U τ).toMeasure| ≤ Z σ + Z τ) :
    |∫ σ, (F σ - ∫ τ, F τ ∂P.posterior ν n y)*G σ ∂P.posterior ν n y| ≤
      4*T*μ*(∫ σ, Z σ ∂P.posterior ν n y) + (2*T/μ+2/T)*(∫ σ, G σ^2 ∂P.posterior ν n y) +
        2/T*∫ σ, F σ^4 ∂P.posterior ν n y := by
  let π := P.posterior ν n y
  let R (σ : Ω) := ∫ ξ, F ξ ∂(resample P y U σ).toMeasure
  let S (σ : Ω) := ∫ ξ, F ξ^2 ∂(resample P y U σ).toMeasure
  let Z' (σ : Ω) := min (Z σ) 2
  have hB : 0 ≤ B := (abs_nonneg _).trans (hF.2 (Stress.Fixed.exterior 0))
  have hF₂ : Test (fun σ => F σ^2) (B^2) := ⟨hF.1.pow_const 2,fun σ => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF.2 σ) 2⟩
  have hF₄ : Test (fun σ => F σ^4) (B^4) := ⟨hF.1.pow_const 4,fun σ => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF.2 σ) 4⟩
  have hg {f : Ω → ℝ} {C : ℝ} (hf : Test f C) :
      (∫ σ, ∫ ξ, f ξ ∂(resample P y U σ).toMeasure ∂π) = ∫ σ, f σ ∂π :=
    Stress.Fixed.Construction.Posterior.conditioned.gibbs _ (P.measurable_code _) 0 (free_isGibbs hν) _ hf
  let D := max B (max (B^2) 2)
  have up {f : Ω → ℝ} {C : ℝ} (hf : Test f C) (hC : C ≤ D) : Test f D :=
    ⟨hf.1,fun σ => (hf.2 σ).trans hC⟩
  have hR : Test R D := up (resample_test hF) (le_max_left _ _)
  have hS : Test S D := up (resample_test hF₂) ((le_max_left _ _).trans (le_max_right _ _))
  have hZ'' : Test Z' D := ⟨hZ.1.min measurable_const,fun σ => by
    rw [abs_of_nonneg (le_min (hZ₀ σ) zero_le_two)]
    exact (min_le_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hv (σ τ : Ω) : |R σ - R τ| ≤ T*(Z' σ + Z' τ) + (S σ + S τ)/T := by
    refine truncate hF hF' hT fun f hf hl => ?_
    have h₁ := h σ τ f hf hl
    have h₂ : |(∫ ξ, f ξ ∂(resample P y U σ).toMeasure) - ∫ ξ, f ξ ∂(resample P y U τ).toMeasure| ≤ 2 := by
      have h₃ := (resample_test (P := P) (y := y) (V := U) hf).2
      exact (abs_sub _ _).trans ((add_le_add (h₃ σ) (h₃ τ)).trans_eq one_add_one_eq_two)
    have h₀ (ξ : Ω) : 0 ≤ Z' ξ := le_min (hZ₀ ξ) zero_le_two
    rcases min_choice (Z σ) 2 with e₁ | e₁
    · rcases min_choice (Z τ) 2 with e₂ | e₂
      · exact h₁.trans_eq (by simp only [Z',e₁,e₂])
      · exact h₂.trans (by simp only [Z'] at h₀ ⊢; rw [e₂]; exact le_add_of_nonneg_left (h₀ σ))
    · exact h₂.trans (by simp only [Z'] at h₀ ⊢; rw [e₁]; exact le_add_of_nonneg_right (h₀ τ))
  have hm : (∫ σ, R σ ∂π) = ∫ σ, F σ ∂π := hg hF
  have he : (∫ σ, (F σ - ∫ τ, F τ ∂π)*G σ ∂π) = ∫ σ, (R σ - ∫ τ, R τ ∂π)*G σ ∂π := by
    let c := ∫ τ, F τ ∂π
    have hT' : Test (fun σ => (F σ - c)*G σ) ((B+|c|)*B) := ⟨(hF.1.sub_const c).mul hG.1,fun σ => by
      rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hF.2 σ) le_rfl)) (hG.2 σ) (abs_nonneg _)
        (by positivity)⟩
    rw [← hg hT',hm]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have h₁ : (∫ ξ, (F ξ - c)*G ξ ∂(resample P y U σ).toMeasure) =
        ∫ ξ, (F ξ - c)*G σ ∂(resample P y U σ).toMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [resample_fixed (P := P) (y := y) (V := U) (σ := σ)] with ξ hξ
      rw [hG' ξ σ fun x hx => hξ x (mt Block.mem_region.mpr hx)]
    change (∫ ξ, (F ξ - c)*G ξ ∂(resample P y U σ).toMeasure) = _
    rw [h₁,integral_mul_const,integral_sub (Integrable.of_bound hF.1.aestronglyMeasurable B
      (.of_forall hF.2)) (integrable_const _),integral_const,probReal_univ,one_smul]
  have hi {f : Ω → ℝ} {C : ℝ} (hf : Test f C) : Integrable f π :=
    Integrable.of_bound hf.1.aestronglyMeasurable C (.of_forall hf.2)
  have h₁ := centre_bound (π := π) hR hZ'' hS (up hG (le_max_left _ _)) hT hμ hv
  have h₂ : (∫ σ, Z' σ^2 ∂π) ≤ 2*∫ σ, Z σ ∂π := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun σ => sq_nonneg _) ((hi hZ).const_mul 2)
      (.of_forall fun σ => ?_)
    have k₁ : 0 ≤ Z' σ := le_min (hZ₀ σ) zero_le_two
    have k₂ : Z' σ ≤ 2 := min_le_right _ _
    have k₃ : Z' σ ≤ Z σ := min_le_left _ _
    change Z' σ^2 ≤ 2*Z σ
    nlinarith only [k₁,k₂,k₃]
  have h₃ : (∫ σ, S σ^2 ∂π) ≤ ∫ σ, F σ^4 ∂π := by
    rw [← hg hF₄]
    refine integral_mono_of_nonneg (.of_forall fun σ => sq_nonneg _) (hi (resample_test hF₄))
      (.of_forall fun σ => ?_)
    refine (square_mean hF₂).trans_eq (integral_congr_ae (.of_forall fun ξ => ?_))
    change (F ξ^2)^2 = F ξ^4
    ring
  change |∫ σ, (F σ - ∫ τ, F τ ∂π)*G σ ∂π| ≤ _
  rw [he]
  refine h₁.trans ?_
  have k₁ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*T*μ by positivity)
  have k₂ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2/T by positivity)
  calc
    _ ≤ 2*T*μ*(2*∫ σ, Z σ ∂π) + (2*T/μ+2/T)*(∫ σ, G σ^2 ∂π) + 2/T*∫ σ, F σ^4 ∂π := by
      linarith only [k₁,k₂]
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
