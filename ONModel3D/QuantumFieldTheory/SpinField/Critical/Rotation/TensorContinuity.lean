module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfSpace
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod

/-! Continuity of the two Schwartz arguments in a reflected product.
This exposes the general seminorm estimate from the private tensor section of
the fixed local `IsingI.Cluster` for use in the labelled half-space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (clusterTensor)
open scoped Topology

section Tensor

open scoped ContDiff
open SchwartzMap

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_iteratedFDeriv_comp_le_of_norm_le_one
    (f : SchwartzMap E ℂ) (L : D →L[ℝ] E) (hL : ‖L‖ ≤ 1) (n : ℕ) (x : D) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right (f.smooth ⊤) x (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

private def testBound (k n : ℕ) (f : SchwartzMap E ℂ) : ℝ :=
  2 ^ k * (Finset.Iic (k, n)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f

private theorem continuous_testBound (k n : ℕ) :
    Continuous (testBound (E := E) k n) :=
  ((schwartz_withSeminorms ℝ E ℂ).continuous_finsetSup_seminorm
    (Finset.Iic (k, n))).const_mul _

private def productBound (k n : ℕ) (f : SchwartzMap E ℂ) (g : SchwartzMap F ℂ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (testBound k n f * testBound k n g)

/-- The Leibniz estimate in `NonzeroQFT.OSTensor`, retaining the two seminorms. -/
private theorem external_bound (k n : ℕ) (f : SchwartzMap E ℂ) (g : SchwartzMap F ℂ) :
    SchwartzMap.seminorm ℝ k n (f.externalProduct g) ≤ productBound k n f g := by
  let Cf := testBound k n f
  let Cg := testBound k n g
  apply SchwartzMap.seminorm_le_bound
  · unfold productBound testBound
    positivity
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y : E × F => f y.1 * g y.2) x‖ ≤
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (Cf * Cg)
  have hf : ContDiff ℝ ∞ (fun y : E × F => f y.1) := f.smooth'.comp contDiff_fst
  have hg : ContDiff ℝ ∞ (fun y : E × F => g y.2) := g.smooth'.comp contDiff_snd
  have hw : ‖x‖ ^ k ≤ (1 + ‖x.1‖) ^ k * (1 + ‖x.2‖) ^ k := by
    rw [← mul_pow, Prod.norm_def]
    apply pow_le_pow_left₀ (by positivity)
    rw [max_le_iff]
    have h := mul_nonneg (norm_nonneg x.1) (norm_nonneg x.2)
    constructor <;> nlinarith [norm_nonneg x.1, norm_nonneg x.2]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hf hg x (by simp)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hif : i ≤ n := Finset.mem_range_succ_iff.mp hi
  have hf' : ‖iteratedFDeriv ℝ i (fun y : E × F => f y.1) x‖ ≤
      ‖iteratedFDeriv ℝ i f x.1‖ :=
    norm_iteratedFDeriv_comp_le_of_norm_le_one f _ (ContinuousLinearMap.norm_fst_le ℝ E F) _ _
  have hg' : ‖iteratedFDeriv ℝ (n - i) (fun y : E × F => g y.2) x‖ ≤
      ‖iteratedFDeriv ℝ (n - i) g x.2‖ :=
    norm_iteratedFDeriv_comp_le_of_norm_le_one g _ (ContinuousLinearMap.norm_snd_le ℝ E F) _ _
  have hCf : (1 + ‖x.1‖) ^ k * ‖iteratedFDeriv ℝ i f x.1‖ ≤ Cf :=
    one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n)) le_rfl hif f x.1
  have hCg : (1 + ‖x.2‖) ^ k * ‖iteratedFDeriv ℝ (n - i) g x.2‖ ≤ Cg :=
    one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n)) le_rfl (Nat.sub_le n i) g x.2
  calc
    _ ≤ ((1 + ‖x.1‖) ^ k * (1 + ‖x.2‖) ^ k) *
        ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x.1‖ *
          ‖iteratedFDeriv ℝ (n - i) g x.2‖) := by gcongr
    _ = (n.choose i : ℝ) * (((1 + ‖x.1‖) ^ k * ‖iteratedFDeriv ℝ i f x.1‖) *
        ((1 + ‖x.2‖) ^ k * ‖iteratedFDeriv ℝ (n - i) g x.2‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hCf hCg (by positivity) (le_trans (by positivity) hCf)) (by positivity)

private theorem continuous_productBound {X : Type*} [TopologicalSpace X] (k n : ℕ)
    {f : X → SchwartzMap E ℂ} {g : X → SchwartzMap F ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => productBound k n (f x) (g x)) :=
  continuous_finsetSum _ fun _ _ =>
    (((continuous_testBound k n).comp hf).mul ((continuous_testBound k n).comp hg)).const_mul _

theorem continuous_externalProduct :
    Continuous (fun x : SchwartzMap E ℂ × SchwartzMap F ℂ => x.1.externalProduct x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, (schwartz_withSeminorms ℝ (E × F) ℂ).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  let B (y : SchwartzMap E ℂ × SchwartzMap F ℂ) :=
    productBound k n (y.1 - x.1) y.2 + productBound k n x.1 (y.2 - x.2)
  have hc : Continuous B :=
    (continuous_productBound k n (continuous_fst.sub continuous_const) continuous_snd).add
      (continuous_productBound k n continuous_const (continuous_snd.sub continuous_const))
  have hz : B x = 0 := by simp [B, productBound, testBound]
  filter_upwards [(hc.tendsto x).eventually_lt_const (hz.trans_lt hε)] with y hy
  have heq : y.1.externalProduct y.2 - x.1.externalProduct x.2 =
      (y.1 - x.1).externalProduct y.2 + x.1.externalProduct (y.2 - x.2) := by
    ext z
    simp [sub_mul, mul_sub]
  rw [heq]
  exact ((map_add_le_add _ _ _).trans
    (add_le_add (external_bound k n _ _) (external_bound k n _ _))).trans_lt hy

theorem continuous_pair_tensor {n m : ℕ} (v : Point 2) :
    Continuous (fun x : Test 2 n × Test 2 m => clusterTensor x.1 x.2 v) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (NonzeroQFT.configSplit 2 n m)).continuous.comp
    (continuous_externalProduct.comp (continuous_fst.prodMk
      ((SchwartzMap.compSubConstCLM ℂ (fun _ : Fin m => v)).continuous.comp continuous_snd)))

end Tensor


theorem continuous_reflectedTensor {n m : ℕ} (R : Reconstruction.Mirror) :
    Continuous (fun x : Test 2 n × Test 2 m => Reconstruction.reflectedTensor R x.1 x.2) := by
  have hc : Continuous (Reconstruction.reflect (n := n) R) :=
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.conjugateTest n).continuous.comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.piCongrRight fun _ : Fin n => R)).continuous
  exact (continuous_pair_tensor 0).comp ((hc.comp continuous_fst).prodMk continuous_snd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
