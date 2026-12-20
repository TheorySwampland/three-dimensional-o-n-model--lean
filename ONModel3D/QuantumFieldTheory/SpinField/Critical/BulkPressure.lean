module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutDecay
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Transfer
import Mathlib.Analysis.Convex.Integral

/-! The one-site consequence of os/vector/fixed.md (1)–(2).
Uniform summability controls the pressure of any collection of
translates. Compare two Gibbs laws in their common finite window
and use stationarity of the law whose mean is being measured. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY.Current (packing)
open scoped Topology

variable {N : ℕ+} {μ ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem spinForm_uniform_le (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hs : Summable (spinTwoPoint ν))
    (S : Finset Site) (t : ℝ) :
    spinForm ν S (fun _ => |t|) ≤ (S.card:ℝ) * (t^2 * ∑' z, spinTwoPoint ν z) := by
  rw [spinForm,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
  rw [← Finset.mul_sum,← sq,sq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hinj : Set.InjOn (fun y => y-x) (S : Set Site) :=
    fun _ _ _ _ h => sub_left_injective h
  rw [← Finset.sum_image (f := spinTwoPoint ν) hinj]
  exact hs.sum_le_tsum _ (fun z _ => hg z)

theorem integral_spin_component (ht : IsTranslationInvariant μ) (i : Fin N) (x : Site) :
    (∫ σ, (σ x).val i ∂μ.toMeasure) = magnetization μ i := by
  have hc : Continuous fun σ : SpinConfiguration N => (σ 0).val i :=
    (EuclideanSpace.proj i).continuous.comp (continuous_spin N 0)
  rw [magnetization_apply,← (translationInvariant_iff μ).mp ht x,integral_translate x μ hc]
  simp [shift,(translationInvariant_iff μ).mp ht x]

theorem bulk_pressure (ht : IsTranslationInvariant μ) (hμ : IsGibbsState β μ)
    (hν : IsGibbsState β ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (hs : Summable (spinTwoPoint ν)) (he : HasComponentPressure ν) (i : Fin N) (t : ℝ)
    {r : ℕ} {S : Finset Site} (hS : S ⊆ box (r+1)) :
    (S.card:ℝ) * (t * magnetization μ i) ≤
      248 * |β| * ((box (r+1) \ box r).card:ℝ) +
      (S.card:ℝ) * (t^2 * (∑' z, spinTwoPoint ν z) / (2 * (N:ℝ))) := by
  let X (σ : SpinConfiguration N) := ∑ x ∈ S, t * (σ x).val i
  have hc (x : Site) : Continuous fun σ : SpinConfiguration N => t * (σ x).val i :=
    ((EuclideanSpace.proj i).continuous.comp (continuous_spin N x)).const_mul _
  have hX : Continuous X := continuous_finsetSum _ fun x _ => hc x
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (μ := μ.toMeasure) (f := X) (Eventually.of_forall fun _ => Set.mem_univ _)
    (hX.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hX.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hmean : (∫ σ, X σ ∂μ.toMeasure) = (S.card:ℝ) * (t * magnetization μ i) := by
    unfold X
    rw [integral_finsetSum _ (fun x _ =>
      (hc x).integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp only [integral_const_mul,integral_spin_component ht,Finset.sum_const,nsmul_eq_mul]
  rw [hmean] at hj
  have hd : DependsOn (fun σ => Real.exp (X σ)) (box (r+1) : Set Site) := by
    intro σ τ hh
    exact congrArg Real.exp (Finset.sum_congr rfl fun x hx => by rw [hh x (hS hx)])
  have hcmp := Infrared.integral_le_of_resamplesWindow r (resamplesWindow_of_gibbs hμ _)
    (resamplesWindow_of_gibbs hν _) hX.rexp (fun _ => (Real.exp_pos _).le) hd
  apply Real.exp_le_exp.mp
  rw [Real.exp_add]
  refine (hj.trans hcmp).trans (mul_le_mul_of_nonneg_left
    ((he i S (fun _ => t)).trans (Real.exp_le_exp.mpr ?_)) (Real.exp_pos _).le)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (spinForm_uniform_le hg hs S t) (by positivity)

theorem mean_pressure (ht : IsTranslationInvariant μ) (hμ : IsGibbsState β μ)
    (hν : IsGibbsState β ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (hs : Summable (spinTwoPoint ν)) (he : HasComponentPressure ν) (i : Fin N) (t : ℝ) :
    t * magnetization μ i ≤ t^2 * (∑' z, spinTwoPoint ν z) / (2 * (N:ℝ)) := by
  let P := packing {0}
  let b := t^2 * (∑' z, spinTwoPoint ν z) / (2 * (N:ℝ))
  have hlim := (P.ratio.const_mul (248 * |β|)).add_const b
  rw [mul_zero,zero_add] at hlim
  refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  obtain ⟨r,hi,ho⟩ := P.cubes n
  let S := Finset.univ.image (P.shift n)
  have hS : S ⊆ box (r+1) := by
    rw [← ho]
    intro x hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    have hm := (mem_move (P.shift n k) 0).mpr (Finset.mem_singleton_self (0:Site))
    rw [add_zero] at hm
    exact P.inner_subset n (P.window_subset n k hm)
  have hc : S.card = P.count n := by
    unfold S
    rw [Finset.card_image_of_injective _ (P.injective n),Finset.card_univ,Fintype.card_fin]
  have h := bulk_pressure ht hμ hν hg hs he i t hS
  rw [hc,← hi,← ho] at h
  have hn : (0:ℝ) < P.count n := Nat.cast_pos.mpr (P.positive n)
  change _ ≤ 248 * |β| * (((P.outer n \ P.inner n).card:ℝ) / P.count n) + b
  rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ hn]
  unfold b
  linarith only [h]

/-- A summable reference law rules out bulk magnetization in every
stationary Gibbs law at the same inverse temperature. -/
theorem magnetization_zero_of_summable (ht : IsTranslationInvariant μ) (hμ : IsGibbsState β μ)
    (hν : IsGibbsState β ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (hs : Summable (spinTwoPoint ν)) (he : HasComponentPressure ν) : magnetization μ = 0 := by
  let X := ∑' z, spinTwoPoint ν z
  have hx : 0 < X := hs.tsum_pos hg 0 (by rw [spinTwoPoint_zero]; norm_num)
  refine PiLp.ext fun i => ?_
  rw [PiLp.zero_apply]
  let m := magnetization μ i
  have h := mean_pressure ht hμ hν hg hs he i (m * (N:ℝ) / X)
  change m * (N:ℝ) / X * m ≤ (m * (N:ℝ) / X)^2 * X / (2 * (N:ℝ)) at h
  field_simp at h
  exact sq_eq_zero_iff.mp (by nlinarith only [h,sq_nonneg m] : m^2 = 0)

theorem spontaneous_zero_of_summable (hν : IsGibbsState β ν)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hs : Summable (spinTwoPoint ν))
    (he : HasComponentPressure ν) : spontaneousMagnetization N β = 0 := by
  apply le_antisymm _ (spontaneousMagnetization_mem_Icc N β).1
  apply le_of_not_gt
  intro h
  obtain ⟨μ,ht,hμ,hm⟩ := (spontaneousMagnetization_pos_iff N β).mp h
  exact hm (magnetization_zero_of_summable ht hμ hν hg hs he)

theorem not_summable_of_ordered (hν : IsGibbsState β ν)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (he : HasComponentPressure ν)
    (hm : 0 < spontaneousMagnetization N β) : ¬ Summable (spinTwoPoint ν) :=
  fun hs => hm.ne' (spontaneous_zero_of_summable hν hg hs he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
