module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Grown.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Slope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Vector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! High moments of the averaged readings in free boxes against their
square means. Large values of a smooth sum of cells are rare enough for
moments above the third, and the other values are controlled by the
square mean. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Layer.Band (Tree.combine)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped ENNReal Topology
local notation "Ω" => SpinConfiguration 2

/-- The free box which belongs to the cell of width 2m+1. -/
@[expose] def cellLaw (m : ℕ) : Measure Ω := (freeCube (32*(2*m+1))).toMeasure

instance (m : ℕ) : IsProbabilityMeasure (cellLaw m) := by
  unfold cellLaw
  infer_instance

/-- The smooth sum of readings minus its mean. -/
@[expose] def blurred (ν : ProbabilityMeasure Ω) (n m : ℕ) (σ : Ω) : ℝ :=
  smooth n m σ - ∫ τ, smooth n m τ ∂ν.toMeasure

/-- The norm of the centred reading in its own free box. -/
@[expose] def height (ν : ProbabilityMeasure Ω) (k m : ℕ) : ℝ := lpNorm (centred ν m) k (cellLaw m)

variable {ν : ProbabilityMeasure Ω}

theorem height_power (ν : ProbabilityMeasure Ω) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    height ν k m ^ k = ∫ σ, |centred ν m σ|^k ∂cellLaw m :=
  lpNorm_power (supported_centred ν m).measurable.aestronglyMeasurable hk

theorem supported_memLp {R : ℕ} {F : Ω → ℝ} (h : Supported R F) (μ : Measure Ω) [IsFiniteMeasure μ] (k : ℝ≥0∞) :
    MemLp F k μ := by
  obtain ⟨B,hB⟩ := h.bounded
  exact MemLp.of_bound h.measurable.aestronglyMeasurable B (.of_forall hB)

theorem supported_integrable {R : ℕ} {F : Ω → ℝ} (h : Supported R F) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable F μ := memLp_one_iff_integrable.mp (supported_memLp h μ 1)

theorem height_mono (ν : ProbabilityMeasure Ω) {k l : ℕ} (h : k ≤ l) (m : ℕ) : height ν k m ≤ height ν l m := by
  have hm := supported_memLp (supported_centred ν m) (cellLaw m) l
  rw [height,height,← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono hm.ne (eLpNorm_le_eLpNorm_of_exponent_le
    (show (k:ℝ≥0∞) ≤ (l:ℕ) by exact_mod_cast h))

/-- The centred reading of a large cell is a smooth sum up to a bounded norm. -/
theorem blurred_error (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ m : ℕ in atTop, lpNorm (fun σ => centred ν (Tree.combine n m) σ - blurred ν n m σ) k
      (cellLaw (Tree.combine n m)) ≤ C := by
  obtain ⟨C,hC,h₁⟩ := free_rescale hν n k
  obtain ⟨B,hB,h₂⟩ := rescale_grows hν n
  refine ⟨max 1 C + ((B*1 : ℕ):ℝ)^(B*1),by positivity,?_⟩
  filter_upwards [h₁,eventually_ge_atTop 1] with m hm hm'
  let E : Ω → ℝ := fun σ => reading (Tree.combine n m) σ - smooth n m σ
  let μ := cellLaw (Tree.combine n m)
  have hE : Supported (5*(2*Tree.combine n m+1)) E := (supported_reading _).sub (supported_smooth n m)
  let c := ∫ σ, E σ ∂ν.toMeasure
  have hc : |c| ≤ ((B*1 : ℕ):ℝ)^(B*1) := by
    have h₃ := h₂ m hm' 1 le_rfl
    simp only [pow_one] at h₃
    exact abs_integral_le_integral_abs.trans h₃
  have he : (fun σ => centred ν (Tree.combine n m) σ - blurred ν n m σ) = E - fun _ => c := by
    funext σ
    have hi : c = (∫ τ, reading (Tree.combine n m) τ ∂ν.toMeasure) - ∫ τ, smooth n m τ ∂ν.toMeasure :=
      integral_sub (supported_integrable (supported_reading _) _) (supported_integrable (supported_smooth n m) _)
    rw [Pi.sub_apply,hi,centred,blurred]
    ring
  rw [he]
  have hk' : (1:ℝ≥0∞) ≤ (k:ℕ) := by exact_mod_cast hk
  refine (lpNorm_sub_le (supported_memLp hE μ k) hk').trans (add_le_add ?_ ?_)
  · have h₃ : lpNorm E k μ ^ k ≤ C := (lpNorm_power hE.measurable.aestronglyMeasurable hk).trans_le hm
    by_contra! h₄
    have h₅ := h₃.trans (le_max_right 1 C)
    have h₆ : lpNorm E k μ ≤ lpNorm E k μ ^ k :=
      le_self_pow₀ ((le_max_left 1 C).trans h₄.le) (by omega)
    linarith only [h₄,h₅,h₆]
  · rw [lpNorm_const (by exact_mod_cast (show k ≠ 0 by omega)) (IsProbabilityMeasure.ne_zero μ)]
    simpa using hc

/-- Splitting at a level: the rest is controlled by the square mean. -/
private theorem split_moment {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ} {R k : ℕ}
    (hF : Supported R F) (hk : 2 ≤ k) {H : ℝ} (hH : 0 ≤ H) :
    (∫ σ, |F σ|^k ∂μ) ≤ (∫ σ in {σ | H < |F σ|}, |F σ|^k ∂μ) + H^(k-2)*∫ σ, |F σ|^2 ∂μ := by
  obtain ⟨B,hB⟩ := hF.bounded
  have hi (j : ℕ) : Integrable (fun σ => |F σ|^j) μ :=
    Integrable.of_bound (hF.measurable.abs.pow_const j).aestronglyMeasurable (B^j) (.of_forall fun σ => by
      rw [Real.norm_eq_abs,abs_pow,abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB σ) j)
  have hs : MeasurableSet {σ | H < |F σ|} := measurableSet_lt measurable_const hF.measurable.abs
  rw [← integral_add_compl hs (hi k)]
  refine add_le_add le_rfl ?_
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (hi k).integrableOn ((hi 2).const_mul _).integrableOn hs.compl fun σ hσ => ?_).trans
    (setIntegral_le_integral ((hi 2).const_mul _) (.of_forall fun σ => by positivity))
  have h₁ : |F σ| ≤ H := not_lt.mp hσ
  calc
    |F σ|^k = |F σ|^(k-2)*|F σ|^2 := by rw [← pow_add,Nat.sub_add_cancel hk]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h₁ _) (by positivity)

private theorem supported_blurred (ν : ProbabilityMeasure Ω) (n m : ℕ) :
    Supported (5*(2*Tree.combine n m+1)) (blurred ν n m) := (supported_smooth n m).sub (supported_const _ _)

/-- One change of the cell width. All constants depend on n and k. -/
theorem height_step (hν : IsFreeBoundaryState betaChi ν) {k n : ℕ} (hk : 2 ≤ k) {C T : ℝ} (hT : 0 < T)
    (h : ∀ᶠ m : ℕ in atTop, ∀ D : ℝ, T ≤ D → (∫ σ, |centred ν m σ|^k ∂cellLaw m) ≤ D^k →
      (∫ σ in {σ | T*D < |blurred ν n m σ|}, |blurred ν n m σ|^k ∂cellLaw (Tree.combine n m)) ≤ C*D^k)
    (hC : C ≤ (1/2)^(k+1)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ m : ℕ in atTop, ∀ D S : ℝ, 1 ≤ S → A*S ≤ D → height ν k m ≤ D →
      height ν 2 (Tree.combine n m) ≤ S → height ν k (Tree.combine n m) < D := by
  obtain ⟨c,hc,h₁⟩ := blurred_error hν n (k := k) (by omega)
  obtain ⟨c',hc',h₂⟩ := blurred_error hν n (k := 2) one_le_two
  let K := 2^(k+1)*(T^(k-2)*(1+c')^2)
  have hK : 0 ≤ K := by positivity
  let A := T + 2*c + (K+1) + 1
  refine ⟨A,by unfold A; nlinarith only [hT,hc,hK],?_⟩
  filter_upwards [h,h₁,h₂] with m hm h₁ h₂ D S hS hD ha hb
  by_contra! hh
  let M := Tree.combine n m
  let μ := cellLaw M
  let W := blurred ν n m
  have hW := supported_blurred ν n m
  have hcM := supported_centred ν M
  have hA : 0 ≤ A := by unfold A; positivity
  have hAS : A ≤ D := (le_mul_of_one_le_right hA hS).trans hD
  have hTD : T ≤ D := le_trans (by unfold A; linarith only [hc,hK]) hAS
  have hD₀ : 0 < D := hT.trans_le hTD
  have hkk : (1:ℝ≥0∞) ≤ (k:ℕ) := by exact_mod_cast (show 1 ≤ k by omega)
  have e₁ : D ≤ lpNorm W k μ + c := by
    have h₃ : centred ν M = (fun σ => centred ν M σ - W σ) + W := by
      funext σ
      simp
    have h₄ := lpNorm_add_le (g := W) (supported_memLp (hcM.sub hW) μ k) hkk
    rw [← h₃] at h₄
    have h₅ : D ≤ lpNorm (centred ν M) k μ := hh
    have h₆ : lpNorm (fun σ => centred ν M σ - W σ) k μ ≤ c := h₁
    have h₇ : lpNorm (centred ν M) k μ ≤ lpNorm (fun σ => centred ν M σ - W σ) k μ + lpNorm W k μ := h₄
    linarith only [h₅,h₆,h₇]
  have e₂ : lpNorm W 2 μ ≤ (1+c')*S := by
    have h₃ : W = centred ν M - fun σ => centred ν M σ - W σ := by
      funext σ
      simp
    have h₄ := lpNorm_sub_le (g := fun σ => centred ν M σ - W σ) (supported_memLp hcM μ 2) (by norm_num)
    rw [← h₃] at h₄
    have h₅ : lpNorm (centred ν M) 2 μ ≤ S := hb
    have h₆ : lpNorm (fun σ => centred ν M σ - W σ) 2 μ ≤ c' := h₂
    nlinarith only [h₄,h₅,h₆,hS,hc']
  have e₃ : D/2 ≤ lpNorm W k μ := by
    have : 2*c ≤ D := le_trans (by unfold A; linarith only [hT,hK]) hAS
    linarith only [e₁,this]
  have e₄ : (D/2)^k ≤ C*D^k + (T*D)^(k-2)*((1+c')*S)^2 := by
    refine (pow_le_pow_left₀ (by positivity) e₃ k).trans ?_
    rw [lpNorm_power hW.measurable.aestronglyMeasurable (by omega)]
    refine (split_moment hW hk (mul_pos hT hD₀).le).trans (add_le_add ?_ ?_)
    · refine hm D hTD ?_
      rw [← height_power ν (by omega)]
      exact pow_le_pow_left₀ lpNorm_nonneg ha k
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h₃ := lpNorm_power hW.measurable.aestronglyMeasurable (μ := μ) (k := 2) two_pos
      rw [← h₃]
      exact pow_le_pow_left₀ lpNorm_nonneg e₂ 2
  have e₅ : D^k = D^(k-2)*D^2 := by rw [← pow_add,Nat.sub_add_cancel hk]
  have e₆ : (1/2:ℝ)^(k+1)*D^k ≤ (T*D)^(k-2)*((1+c')*S)^2 := by
    have h₃ := mul_le_mul_of_nonneg_right hC (show 0 ≤ D^k by positivity)
    have h₄ : (D/2)^k = 2*((1/2)^(k+1)*D^k) := by
      rw [div_pow,pow_succ,one_div,inv_pow]
      ring
    linarith only [e₄,h₃,h₄]
  have e₇ : D^2 ≤ K*S^2 := by
    have hp : 0 < D^(k-2) := by positivity
    refine le_of_mul_le_mul_left ?_ hp
    have h₃ := mul_le_mul_of_nonneg_left e₆ (show (0:ℝ) ≤ 2^(k+1) by positivity)
    have h₄ : (2:ℝ)^(k+1)*((1/2)^(k+1)*D^k) = D^k := by
      rw [← mul_assoc,← mul_pow]
      norm_num
    rw [h₄,e₅,mul_pow] at h₃
    refine h₃.trans_eq ?_
    unfold K
    ring
  have e₈ : (K+1)*S < D := by
    have h₃ : (K+1)*S < A*S := mul_lt_mul_of_pos_right (by unfold A; linarith only [hT,hc]) (by linarith only [hS])
    exact h₃.trans_le hD
  have e₉ : ((K+1)*S)^2 < D^2 := pow_lt_pow_left₀ e₈ (by positivity) two_ne_zero
  have e₁₀ : K*S^2 ≤ ((K+1)*S)^2 := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith only [hK]
  linarith only [e₇,e₉,e₁₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
