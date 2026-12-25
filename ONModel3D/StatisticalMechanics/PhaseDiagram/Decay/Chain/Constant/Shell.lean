module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.ConvexKernel

/-! The cut-off Newton kernel and the Laplacian of its product with a cap: the two windows
left over in the expansion of an ordinary label, one at a small and one at a large radius,
item 5 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian divField slope)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (contDiff_slope)
open scoped Topology

variable {ε δ M r : ℝ} {x y c u : Space} {f g b : Space → ℝ}

private theorem slope_mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin 3) :
    slope (fun y => f y * g y) i = fun x => f x * slope g i x + g x * slope f i x := by
  funext x
  unfold Newton.slope
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  simp

private theorem slope_add (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin 3) (x : Space) :
    slope (fun y => f y + g y) i x = slope f i x + slope g i x := by
  unfold Newton.slope
  rw [fderiv_fun_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  simp

/-- The Laplacian of a product. -/
theorem laplacian_mul (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Space) :
    laplacian (fun y => f y * g y) x =
      f x * laplacian g x + 2 * ∑ i, slope f i x * slope g i x + g x * laplacian f x := by
  have h1 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hf1 := hf.of_le h1
  have hg1 := hg.of_le h1
  simp only [laplacian,divField]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf2 := contDiff_slope hf i
  have hg2 := contDiff_slope hg i
  rw [slope_mul hf1 hg1 i,slope_add (hf1.mul hg2) (hg1.mul hf2),slope_mul hf1 hg2,slope_mul hg1 hf2]
  ring

theorem exists_cap_bound : ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ x,
    |laplacian (cap ε) x| ≤ K / ε ^ 2 ∧ ∀ i, |slope (cap ε) i x| ≤ K / ε := by
  obtain ⟨K,hK,h1⟩ := exists_well_bound
  have h2 (i : Fin 3) : ∃ C : ℝ, ∀ x, ‖slope (cap 1) i x‖ ≤ C :=
    ((compact_cap one_pos).fderiv_apply (𝕜 := ℝ) (Newton.axis i)).exists_bound_of_continuous
      (contDiff_slope (contDiff_cap 1) i).continuous
  choose C hC using h2
  have hC0 (i : Fin 3) : 0 ≤ C i := (norm_nonneg _).trans (hC i 0)
  have hS : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  refine ⟨4 * Real.pi * K + ∑ i, C i,by positivity,fun ε hε x => ⟨?_,fun i => ?_⟩⟩
  · have h3 := h1 ε hε x
    rw [well,abs_mul,abs_neg,abs_inv,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)] at h3
    refine h3.trans ?_
    rw [← mul_div_assoc]
    gcongr
    linarith
  · have h : cap ε = fun z => cap 1 (ε⁻¹ • z) := by
      funext z
      simp only [cap,norm_smul,norm_inv,Real.norm_eq_abs,mul_pow,inv_pow,sq_abs,one_pow,div_one]
      congr 2
      ring
    rw [h,Tensor.slope_rescale,abs_mul,abs_of_pos (inv_pos.mpr hε),inv_mul_eq_div]
    gcongr
    refine (hC i _).trans ?_
    have := Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i)
    have : 0 < 4 * Real.pi * K := by positivity
    linarith

theorem contDiff_shift (hf : ContDiff ℝ 2 f) (c : Space) : ContDiff ℝ 2 fun y => f (y - c) :=
  hf.comp (contDiff_id.sub contDiff_const)

/-- A cap times a function which is harmonic at the point. -/
theorem exists_shell_bound : ∃ K : ℝ, 0 < K ∧ ∀ (ε : ℝ) (c : Space) (b : Space → ℝ) (x : Space)
    (B B' : ℝ), 0 < ε → ContDiff ℝ 2 b → laplacian b x = 0 → |b x| ≤ B → (∀ i, |slope b i x| ≤ B') →
      |laplacian (fun y => cap ε (y - c) * b y) x| ≤ K * (B / ε ^ 2 + B' / ε) := by
  obtain ⟨K,hK,h1⟩ := exists_cap_bound
  refine ⟨6 * K,by positivity,fun ε c b x B B' hε hb h0 hB hB' => ?_⟩
  obtain ⟨h2,h3⟩ := h1 ε hε (x - c)
  have hB1 : 0 ≤ B' := (abs_nonneg _).trans (hB' 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have h4 (i : Fin 3) : slope (fun y => cap ε (y - c)) i x = slope (cap ε) i (x - c) := by
    simp only [Newton.slope]
    rw [fderiv_comp_sub]
  rw [laplacian_mul (contDiff_shift (contDiff_cap ε) c) hb,h0,mul_zero,zero_add,laplacian_translate]
  simp only [h4]
  have h5 : |∑ i, slope (cap ε) i (x - c) * slope b i x| ≤ 3 * (K / ε * B') := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (?_ : _ ≤ K / ε * B')).trans_eq
      (by simp))
    rw [abs_mul]
    exact mul_le_mul (h3 i) (hB' i) (abs_nonneg _) (by positivity)
  have h6 : |b x * laplacian (cap ε) (x - c)| ≤ B * (K / ε ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hB h2 (abs_nonneg _) hB0
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_two]
  have h7 : 0 ≤ B * (K / ε ^ 2) := by positivity
  calc _ ≤ 2 * (3 * (K / ε * B')) + B * (K / ε ^ 2) := by gcongr
    _ ≤ 6 * (K / ε * B') + 6 * (B * (K / ε ^ 2)) := by linarith
    _ = _ := by ring

/-- The Newton kernel cut off near its pole. -/
def source (δ : ℝ) (x : Space) : ℝ := (1 - cap δ x) * ‖x‖⁻¹

theorem collar_eq (δ : ℝ) (u x : Space) :
    collar δ (x - u) = -(4 * Real.pi)⁻¹ * laplacian (fun y => source δ (y - u)) x := by
  rw [laplacian_translate]
  rfl

theorem contDiff_source (hδ : 0 < δ) : ContDiff ℝ 2 (source δ) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst hx
    have h1 : source δ =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0:Space) hδ] with y hy
      rw [source,cap_one hδ (mem_ball_zero_iff.mp hy).le,sub_self,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · exact ((contDiff_const.sub (contDiff_cap δ)).contDiffAt).mul
      ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx))

theorem source_eq (hδ : 0 < δ) (h : 3 / 2 * δ ≤ ‖x‖) : source δ x = ‖x‖⁻¹ := by
  rw [source,cap_zero hδ h,sub_zero,one_mul]

private theorem source_near (hδ : 0 < δ) (h : 3 / 2 * δ < ‖x‖) :
    source δ =ᶠ[𝓝 x] Tensor.radial 0 id := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
  rw [source_eq hδ (le_of_lt hy),Tensor.radial,sub_zero]
  rfl

theorem laplacian_source (hδ : 0 < δ) (h : 3 / 2 * δ < ‖x‖) : laplacian (source δ) x = 0 := by
  have h0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have h1 : deriv (id : ℝ → ℝ) = fun _ => 1 := funext fun t => deriv_id t
  rw [laplacian_congr (source_near hδ h),Tensor.laplacian_radial_of_ne contDiff_id h0,h1]
  simp

theorem slope_source (hδ : 0 < δ) (h : 3 / 2 * δ < ‖x‖) (i : Fin 3) :
    |slope (source δ) i x| ≤ (‖x‖⁻¹) ^ 2 := by
  have h0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have h2 : slope (source δ) i x = slope (Tensor.radial 0 id) i x := by
    rw [Newton.slope,Newton.slope,(source_near hδ h).fderiv_eq]
  rw [h2,Tensor.slope_radial contDiff_id h0,deriv_id,one_mul,sub_zero,abs_mul,abs_neg,
    abs_of_nonneg (by positivity)]
  have h3 : |x i - (0:Space) i| ≤ ‖x‖ := by simpa using Tensor.abs_apply_le x i
  calc _ ≤ ‖x‖⁻¹ ^ 3 * ‖x‖ := by gcongr
    _ = _ := by field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
