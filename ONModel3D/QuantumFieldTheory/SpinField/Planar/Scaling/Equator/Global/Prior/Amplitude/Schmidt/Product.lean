module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Nuclear size of an integral of products

If both factors have mean square at most one, then the compression of the
integrated product has nuclear size at most one. The size is also stable
under averages and positive multiples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt

open MeasureTheory Set Matrix

section Algebra

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {W F : Matrix ι κ ℝ} {c s : ℝ}

theorem Contraction.le (h : Contraction W) (a : ι → ℝ) (b : κ → ℝ) :
    a ⬝ᵥ W *ᵥ b ≤ (a ⬝ᵥ a + b ⬝ᵥ b) / 2 := by
  refine le_of_sq_le_sq ((h a b).trans ?_) (by linarith only [dot_self_nonneg a,dot_self_nonneg b])
  nlinarith only [sq_nonneg (a ⬝ᵥ a - b ⬝ᵥ b)]

theorem pair_outer (W : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    ∑ i, ∑ j, W i j * (a i * b j) = a ⬝ᵥ W *ᵥ b := by
  simp only [dotProduct,mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Nuclear.smul (h : Nuclear F c) (hs : 0 ≤ s) : Nuclear (s • F) (s * c) := by
  intro W hW
  have he : pair W (s • F) = s * pair W F := by
    simp only [pair,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (h W hW) hs

end Algebra

variable {S T X Y ι κ : Type*} [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q : X → ι} {r : Y → κ}

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem compress_smul (s : ℝ) (K : X → Y → ℝ) :
    compress μ ν q r (fun x y => s * K x y) = s • compress μ ν q r K := by
  ext i j
  simp only [compress,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,integral_const_mul,mul_div_assoc]

section Product

variable {σ : Measure S} [SFinite σ] {f : S × X → ℝ} {g : S × Y → ℝ}

omit [IsProbabilityMeasure μ] [SFinite σ] in
theorem integrable_square (hf : Measurable f)
    (h : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂(σ.prod μ) ≤ 1) :
    Integrable (fun z => f z ^ 2) (σ.prod μ) ∧ ∫ z, f z ^ 2 ∂(σ.prod μ) ≤ 1 := by
  have hi : Integrable (fun z => f z ^ 2) (σ.prod μ) :=
    ⟨(hf.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr
        (h.trans_lt ENNReal.one_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hi.1]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)

theorem cells_square (hq : Measurable q) (hf : Measurable f)
    (h : Integrable (fun z => f z ^ 2) (σ.prod μ)) :
    ∀ᵐ s ∂σ, (fun i => cell μ q (fun x => f (s,x)) i) ⬝ᵥ (fun i => cell μ q (fun x => f (s,x)) i) ≤
      ∫ x, f (s,x) ^ 2 ∂μ := by
  filter_upwards [h.prod_right_ae] with s hs
  have hm : AEStronglyMeasurable (fun x => f (s,x)) μ :=
    (hf.comp measurable_prodMk_left).aestronglyMeasurable
  have hi : Integrable (fun x => f (s,x)) μ :=
    ((memLp_two_iff_integrable_sq hm).mpr hs).integrable (by norm_num)
  simp only [dotProduct,← sq]
  exact sum_cell_sq_le hq hi hs

theorem product_integrable (hf : Measurable f) (hg : Measurable g)
    (hF : Integrable (fun z => f z ^ 2) (σ.prod μ)) (hG : Integrable (fun z => g z ^ 2) (σ.prod ν)) :
    Integrable (fun z : S × X × Y => f (z.1,z.2.1) * g (z.1,z.2.2)) (σ.prod (μ.prod ν)) := by
  have h₁ := ((MeasurePreserving.id σ).prod
    (measurePreserving_fst (μ := μ) (ν := ν))).integrable_comp_of_integrable hF
  have h₂ := ((MeasurePreserving.id σ).prod
    (measurePreserving_snd (μ := μ) (ν := ν))).integrable_comp_of_integrable hG
  refine (h₁.add h₂).mono' ?_ (.of_forall fun z => ?_)
  · exact ((hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
  change |f (z.1,z.2.1) * g (z.1,z.2.2)| ≤ f (z.1,z.2.1) ^ 2 + g (z.1,z.2.2) ^ 2
  rw [abs_mul]
  nlinarith only [sq_nonneg (|f (z.1,z.2.1)| - |g (z.1,z.2.2)|),sq_abs (f (z.1,z.2.1)),
    sq_abs (g (z.1,z.2.2)),sq_nonneg (f (z.1,z.2.1)),sq_nonneg (g (z.1,z.2.2))]

theorem nuclear_product (hq : Measurable q) (hr : Measurable r) (hf : Measurable f)
    (hg : Measurable g) (hF : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂(σ.prod μ) ≤ 1)
    (hG : ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂(σ.prod ν) ≤ 1) :
    Nuclear (compress μ ν q r fun x y => ∫ s, f (s,x) * g (s,y) ∂σ) 1 := by
  obtain ⟨hf₂,hf₁⟩ := integrable_square hf hF
  obtain ⟨hg₂,hg₁⟩ := integrable_square hg hG
  have hi := product_integrable hf hg hf₂ hg₂
  have hc (i : ι) (j : κ) : Integrable (fun z : S × X × Y => f (z.1,z.2.1) * g (z.1,z.2.2))
      (σ.prod ((μ.prod ν).restrict ((q ⁻¹' {i}) ×ˢ (r ⁻¹' {j})))) := by
    have h := hi.restrict (s := univ ×ˢ ((q ⁻¹' {i}) ×ˢ (r ⁻¹' {j})))
    rwa [← Measure.prod_restrict,Measure.restrict_univ] at h
  have he (i : ι) (j : κ) (s : S) :
      (∫ z in (q ⁻¹' {i}) ×ˢ (r ⁻¹' {j}), f (s,z.1) * g (s,z.2) ∂(μ.prod ν)) /
        √(μ.real (q ⁻¹' {i}) * ν.real (r ⁻¹' {j})) =
      cell μ q (fun x => f (s,x)) i * cell ν r (fun y => g (s,y)) j := by
    rw [setIntegral_prod_mul (fun x => f (s,x)) (fun y => g (s,y)),
      Real.sqrt_mul measureReal_nonneg,mul_div_mul_comm]
    rfl
  have hu (i : ι) (j : κ) : Integrable (fun s => cell μ q (fun x => f (s,x)) i *
      cell ν r (fun y => g (s,y)) j) σ := by
    simp only [← he]
    exact (hc i j).integral_prod_left.div_const _
  have hK : Integrable (fun z : X × Y => ∫ s, f (s,z.1) * g (s,z.2) ∂σ) (μ.prod ν) :=
    hi.integral_prod_right
  have hm (i : ι) (j : κ) : compress μ ν q r (fun x y => ∫ s, f (s,x) * g (s,y) ∂σ) i j =
      ∫ s, cell μ q (fun x => f (s,x)) i * cell ν r (fun y => g (s,y)) j ∂σ := by
    rw [compress_eq hK,cell,preimage_pair,measureReal_prod_prod,
      integral_integral_swap (f := fun (z : X × Y) (s : S) => f (s,z.1) * g (s,z.2)) (hc i j).swap,← integral_div]
    simp only [he]
  intro W hW
  have hp : pair W (compress μ ν q r fun x y => ∫ s, f (s,x) * g (s,y) ∂σ) =
      ∫ s, (fun i => cell μ q (fun x => f (s,x)) i) ⬝ᵥ W *ᵥ
        (fun j => cell ν r (fun y => g (s,y)) j) ∂σ := by
    simp only [← pair_outer]
    refine Eq.symm ((integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hu i j).const_mul (W i j)).trans (Finset.sum_congr rfl fun i _ => ?_))
    refine (integral_finsetSum _ fun j _ => (hu i j).const_mul (W i j)).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    rw [hm,integral_const_mul]
  rw [hp]
  have hs : ∀ᵐ s ∂σ, (fun i => cell μ q (fun x => f (s,x)) i) ⬝ᵥ W *ᵥ
      (fun j => cell ν r (fun y => g (s,y)) j) ≤
        ((∫ x, f (s,x)^2 ∂μ) + ∫ y, g (s,y)^2 ∂ν) / 2 := by
    filter_upwards [cells_square hq hf hf₂,cells_square hr hg hg₂] with s h₁ h₂
    refine (hW.le _ _).trans ?_
    linarith only [h₁,h₂]
  have hl : Integrable (fun s => (fun i => cell μ q (fun x => f (s,x)) i) ⬝ᵥ W *ᵥ
      (fun j => cell ν r (fun y => g (s,y)) j)) σ := by
    simp only [← pair_outer]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hu i j).const_mul _
  refine (integral_mono_ae hl ((hf₂.integral_prod_left.add hg₂.integral_prod_left).div_const 2)
    hs).trans ?_
  rw [integral_div]
  have ha := integral_add hf₂.integral_prod_left hg₂.integral_prod_left
  rw [← integral_prod _ hf₂,← integral_prod _ hg₂] at ha
  change (∫ s, (∫ x, f (s,x)^2 ∂μ) + ∫ y, g (s,y)^2 ∂ν ∂σ) = _ at ha
  change (∫ s, (∫ x, f (s,x)^2 ∂μ) + ∫ y, g (s,y)^2 ∂ν ∂σ) / 2 ≤ 1
  rw [ha]
  linarith only [hf₁,hg₁]

end Product

theorem integrable_bounded {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsFiniteMeasure m]
    {f : Ω → ℝ} {L : ℝ} (hf : Measurable f) (h : ∀ z, |f z| ≤ L) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable L (.of_forall h)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] in
theorem nuclear_average {τ : Measure T} [IsProbabilityMeasure τ] {K : T → X → Y → ℝ} {c L : ℝ}
    (hK : Measurable fun z : T × X × Y => K z.1 z.2.1 z.2.2) (hL : ∀ t x y, |K t x y| ≤ L)
    (h : ∀ t, Nuclear (compress μ ν q r (K t)) c) :
    Nuclear (compress μ ν q r fun x y => ∫ t, K t x y ∂τ) c := by
  have hi : Integrable (fun z : T × X × Y => K z.1 z.2.1 z.2.2) (τ.prod (μ.prod ν)) :=
    integrable_bounded hK fun z => hL _ _ _
  have ht (t : T) : Integrable (fun z : X × Y => K t z.1 z.2) (μ.prod ν) :=
    integrable_bounded (hK.comp measurable_prodMk_left) fun z => hL _ _ _
  have hc (i : ι) (j : κ) : Integrable (fun z : T × X × Y => K z.1 z.2.1 z.2.2)
      (τ.prod ((μ.prod ν).restrict ((q ⁻¹' {i}) ×ˢ (r ⁻¹' {j})))) :=
    integrable_bounded hK fun z => hL _ _ _
  have hp : Integrable (fun z : X × Y => ∫ t, K t z.1 z.2 ∂τ) (μ.prod ν) := hi.integral_prod_right
  have he (i : ι) (j : κ) (t : T) : compress μ ν q r (K t) i j =
      (∫ z in (q ⁻¹' {i}) ×ˢ (r ⁻¹' {j}), K t z.1 z.2 ∂(μ.prod ν)) /
        √(μ.real (q ⁻¹' {i}) * ν.real (r ⁻¹' {j})) := by
    rw [compress_eq (ht t),cell,preimage_pair,measureReal_prod_prod]
  have hu (i : ι) (j : κ) : Integrable (fun t => compress μ ν q r (K t) i j) τ := by
    simp only [he]
    exact (hc i j).integral_prod_left.div_const _
  have hm (i : ι) (j : κ) : compress μ ν q r (fun x y => ∫ t, K t x y ∂τ) i j =
      ∫ t, compress μ ν q r (K t) i j ∂τ := by
    rw [compress_eq hp,cell,preimage_pair,measureReal_prod_prod,
      integral_integral_swap (f := fun (z : X × Y) (t : T) => K t z.1 z.2) (hc i j).swap,← integral_div]
    simp only [he]
  intro W hW
  have hs : pair W (compress μ ν q r fun x y => ∫ t, K t x y ∂τ) =
      ∫ t, pair W (compress μ ν q r (K t)) ∂τ := by
    simp only [pair]
    refine Eq.symm ((integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hu i j).const_mul (W i j)).trans (Finset.sum_congr rfl fun i _ => ?_))
    refine (integral_finsetSum _ fun j _ => (hu i j).const_mul (W i j)).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    rw [hm,integral_const_mul]
  rw [hs]
  have hb := integral_mono (μ := τ) (f := fun t => pair W (compress μ ν q r (K t)))
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hu i j).const_mul _)
    (integrable_const c) fun t => h t W hW
  simpa using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt
end
