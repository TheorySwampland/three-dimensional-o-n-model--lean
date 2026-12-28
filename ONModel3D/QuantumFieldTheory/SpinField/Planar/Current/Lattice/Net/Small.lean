module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Smeared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Reading

/-!
# Moving a magnetic test between two spacings

A test with small values has a small reading in mean, uniformly in the
spacing. The reading of a shifted configuration at a coarser spacing is
the reading of a moved test at the given spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open QFTInfra.Lattice.MaximalCorrelation renaming translate → slide
open Current.Lattice.Layer (load mesh mesh_pos Loaded form_bound smeared_plane window_finite)
open Current.Lattice.Identify (sampled)
open Recovery.Smooth (mean_bound)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a b s : Spacing}

/-- The mean of a finite weighted sum of one spin component. -/
theorem weight_mean (hν : IsFreeBoundaryState betaChi ν) {Y : Finset Site} {w : Site → ℝ} {d : ℝ}
    (hd : 0 < d) (hw : spinForm ν Y (fun x => |w x|) ≤ d ^ 2) (c : Fin 2) :
    (∫ σ, |∑ x ∈ Y, w x * (σ x).val c| ∂ν.toMeasure) ≤ d := by
  have h : spinForm ν Y w ≤ d ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) hw
    refine mul_le_mul_of_nonneg_right ?_ (Threshold.twoPoint_nonneg hν _)
    rw [← abs_mul]
    exact le_abs_self _
  refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))) (mean_bound hν hd h c)
  have he : weightedSpin Y w σ c = ∑ x ∈ Y, w x * (σ x).val c := by
    change (EuclideanSpace.proj (𝕜 := ℝ) c : SpinSpace 2 →L[ℝ] ℝ) (∑ x ∈ Y, w x • (σ x).val) = _
    rw [map_sum]
    rfl
  exact congrArg abs he.symm

/-- Small tests on a fixed ball have small readings. -/
theorem small_reading (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a : Spacing in atBot, ∀ (g : SpinTest 2) (e : ℝ), 0 < e →
      (∀ y, ‖g y‖ ≤ e) → (∀ y, g y ≠ 0 → ‖y‖ ≤ R) →
        (∫ σ, |sampled z S a σ g| ∂ν.toMeasure) ≤ B * e := by
  obtain ⟨C, hC, hc⟩ := form_bound hν hS h (B := 1) one_pos R
  have hq := Real.sqrt_pos.mpr hC
  refine ⟨2 * Real.sqrt C, by positivity, ?_⟩
  filter_upwards [hc] with a ha g e he hg hs
  have ha₀ : 0 < a.val := a.property
  have hm := mesh_pos z a
  let Y := (window_finite a R).toFinset
  have hsup (x : Site) (c : Fin 2) (hx : load z a g x c ≠ 0) : a.val * ‖x‖ ≤ R := by
    have h₁ : g (fun i => a.val * (x i : ℝ)) ≠ 0 := fun h₀ => hx (by
      change mesh z a * g (fun i => a.val * (x i : ℝ)) c = 0
      rw [h₀]
      exact mul_zero _)
    have h₂ := hs _ h₁
    rw [mul_comm, ← le_div_iff₀ ha₀]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg ((norm_nonneg _).trans h₂) ha₀.le)).mpr fun i => ?_
    rw [le_div_iff₀ ha₀, mul_comm]
    have h₃ := (norm_le_pi_norm (fun i => a.val * (x i : ℝ)) i).trans h₂
    rwa [norm_mul, Real.norm_of_nonneg ha₀.le] at h₃
  have hY (x : Site) (c : Fin 2) (hx : load z a g x c ≠ 0) : x ∈ Y :=
    (window_finite a R).mem_toFinset.mpr (hsup x c hx)
  have hform (c : Fin 2) : spinForm ν Y (fun x => |load z a g x c|) ≤ (Real.sqrt C * e) ^ 2 := by
    have hl : Loaded z a 1 R fun x => e⁻¹ * load z a g x c := by
      refine ⟨fun x => ?_, fun x hx => hsup x c (right_ne_zero_of_mul hx)⟩
      rw [abs_mul, abs_of_pos (inv_pos.mpr he), load, abs_mul, abs_of_pos hm, one_mul,
        inv_mul_le_iff₀ he, mul_comm]
      exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ c).trans (hg _)) hm.le
    have h₁ := ha Y _ hl
    have h₂ : spinForm ν Y (fun x => |e⁻¹ * load z a g x c|) =
        e⁻¹ ^ 2 * spinForm ν Y fun x => |load z a g x c| := by
      simp only [spinForm, Finset.mul_sum, abs_mul, abs_of_pos (inv_pos.mpr he)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h₂, inv_pow, inv_mul_le_iff₀ (by positivity)] at h₁
    rw [mul_pow, Real.sq_sqrt hC.le, mul_comm]
    exact h₁
  have hint (c : Fin 2) : Integrable (fun σ : SpinConfiguration 2 =>
      |∑ x ∈ Y, load z a g x c * (σ x).val c|) ν.toMeasure := by
    have hv (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val := by
      have h : Continuous fun σ : SpinConfiguration 2 => σ x := continuous_apply x
      exact continuous_subtypeVal.comp h
    exact (continuous_finsetSum _ fun x _ => continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp (hv x))).abs.integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hsum (σ : SpinConfiguration 2) : sampled z S a σ g =
      (∑ x ∈ Y, load z a g x 0 * (σ x).val 0) + ∑ x ∈ Y, load z a g x 1 * (σ x).val 1 := by
    change (z a).val * S a σ g = _
    rw [smeared_plane hS a g Y hY, Layer.plane]
    change (∑ x : ↥Y, ∑ c, load z a g x.val c * (σ x.val).val c) = _
    rw [Finset.sum_coe_sort Y fun x => ∑ c, load z a g x c * (σ x).val c]
    simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
    rfl
  have hd : 0 < Real.sqrt C * e := by positivity
  have h₀ := weight_mean hν hd (hform 0) 0
  have h₁ := weight_mean hν hd (hform 1) 1
  have hle : (∫ σ, |sampled z S a σ g| ∂ν.toMeasure) ≤
      ∫ σ, (|∑ x ∈ Y, load z a g x 0 * (σ x).val 0| + |∑ x ∈ Y, load z a g x 1 * (σ x).val 1|)
        ∂ν.toMeasure := by
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((hint 0).add (hint 1))
      (.of_forall fun σ => ?_)
    dsimp only
    rw [hsum]
    exact abs_add_le _ _
  refine (hle.trans_eq (integral_add (hint 0) (hint 1))).trans ((add_le_add h₀ h₁).trans_eq ?_)
  ring

/-- A test dilated by s and translated by u. -/
def moved (s : Spacing) (u : Point 2) : SpinTest 2 →L[ℝ] SpinTest 2 :=
  (SchwartzMap.compSubConstCLM ℝ u).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (Scaling.Dilation.space s).symm)

theorem moved_apply (s : Spacing) (u : Point 2) (f : SpinTest 2) (y : Point 2) :
    moved s u f y = f (s.val⁻¹ • (y - u)) := rfl

/-- The reading of a shifted configuration at the coarser spacing. -/
theorem sampled_moved (hS : IsRawField S) (z : Spacing → Spacing) (h : a.val = s.val * b.val)
    (v : Site) (f : SpinTest 2) (σ : SpinConfiguration 2) :
    sampled z S b (slide v σ) f = ((z b).val / (z a).val * s.val⁻¹ ^ 3) *
      sampled z S a σ (moved s (location a v) f) := by
  have hs : s.val ≠ 0 := ne_of_gt s.property
  have hz : (z a).val ≠ 0 := ne_of_gt (z a).property
  have h₁ := (hS b).2 (slide v σ) f
  have h₂ := ((hS a).2 σ (moved s (location a v) f)).mul_left (s.val⁻¹ ^ 3)
  rw [← (Equiv.addLeft v).hasSum_iff] at h₂
  have he : S b (slide v σ) f = s.val⁻¹ ^ 3 * S a σ (moved s (location a v) f) := by
    refine h₁.unique (h₂.congr_fun fun x => ?_)
    have hp : s.val⁻¹ • ((fun k => a.val * ((v + x) k : ℝ)) - location a v) =
        fun k => b.val * (x k : ℝ) := by
      funext k
      simp only [Pi.smul_apply, Pi.sub_apply, location, Pi.add_apply, Int.cast_add, smul_eq_mul, h]
      field_simp
      ring
    simp only [Function.comp_apply, Equiv.coe_addLeft, moved_apply, slide]
    rw [hp, h]
    field_simp
  change (z b).val * S b (slide v σ) f = _ * ((z a).val * S a σ (moved s (location a v) f))
  rw [he]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
