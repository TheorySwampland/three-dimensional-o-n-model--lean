module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ReflectedMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tuple
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample

/-! Pointwise domination of mixed moments, as needed for the one-step flat
limits of large-charge/exponent.md. Joint positivity of the spin moments allows
every signed window to be replaced by a nonnegative one, separately in each slot.
The comparison is homogeneous and passes to every normalization of the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter MeasureTheory QFTInfra.Foundation
open Critical (RealTest componentTest weightedSpin HasPositiveSpinMoments)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N} {n : ℕ}

def windowWeight (r : Scale) (f : RealTest) (x : Site) : ℝ :=
  r.val ^ (-(5 : ℝ)/2) * f (samplePoint r x)

/-- A component of the uncentered field on a window of compact support is a finite sum. -/
theorem fluctuation_component (r : Scale) (i : Fin N) (f : RealTest) {S : Finset Site}
    (hS : ∀ x ∉ S, f (samplePoint r x) = 0) (σ : SpinConfiguration N) :
    fluctuation 0 r σ (componentTest i f) = weightedSpin S (windowWeight r f) σ i := by
  have he (x : Site) : r.val ^ (-(5 : ℝ)/2) *
      ⟪componentTest i f (fun j => (x j : ℝ) / r.val),(σ x).val - 0⟫_ℝ =
      windowWeight r f x * (σ x).val i := by
    rw [sub_zero,Critical.componentTest_apply,real_inner_smul_left,
      EuclideanSpace.inner_single_left,map_one,one_mul,← mul_assoc]
    rfl
  have h := (isFluctuation 0 r).2 σ (componentTest i f)
  simp only [he] at h
  rw [Critical.weightedSpin_apply]
  refine h.unique (hasSum_sum_of_ne_finset_zero fun x hx => ?_)
  rw [windowWeight,hS x hx,mul_zero,zero_mul]

theorem exists_sample_finset {I : Type*} [Fintype I] (r : Scale) (g : I → RealTest)
    (hg : ∀ i, HasCompactSupport (⇑(g i))) :
    ∃ S : Finset Site, ∀ i, ∀ x ∉ S, g i (samplePoint r x) = 0 := by
  classical
  refine ⟨Finset.univ.biUnion fun i => (compactSample r (g i) (hg i)).support,fun i x hx => ?_⟩
  rw [← compactSample_apply r (g i) (hg i) x]
  by_contra h
  exact hx (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finsupp.mem_support_iff.mpr h⟩)

theorem abs_mixedMoment_le_at_scale (hp : HasPositiveSpinMoments ν) (r : Scale) (t : ℝ)
    (l : Fin n → Fin N) (f g : Fin n → RealTest) (hg : ∀ i, HasCompactSupport (⇑(g i)))
    (h : ∀ i x, |f i x| ≤ g i x) :
    |mixedMoment (ν.map (fun σ => t • fluctuation 0 r σ)) (fun i => componentTest (l i) (f i))| ≤
      |mixedMoment (ν.map (fun σ => t • fluctuation 0 r σ))
        (fun i => componentTest (l i) (g i))| := by
  obtain ⟨S,hS⟩ := exists_sample_finset r g hg
  have hf (i : Fin n) (x : Site) (hx : x ∉ S) : f i (samplePoint r x) = 0 :=
    abs_eq_zero.mp (le_antisymm ((h i _).trans_eq (hS i x hx)) (abs_nonneg _))
  rw [mixedMoment_smul_fluctuation,mixedMoment_smul_fluctuation,abs_mul,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [mixedMoment_fluctuation,fun i => fluctuation_component r (l i) (f i) (hf i),
    fun i => fluctuation_component r (l i) (g i) (hS i)]
  rw [Critical.integral_product_weightedSpin,Critical.integral_product_weightedSpin]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun z _ => ?_)
    (le_abs_self _))
  rw [abs_mul,abs_of_nonneg (hp _ _ _),Finset.abs_prod]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_)
    (hp _ _ _)
  rw [windowWeight,windowWeight,abs_mul,abs_of_nonneg (Real.rpow_nonneg r.property.le _)]
  exact mul_le_mul_of_nonneg_left (h i _) (Real.rpow_nonneg r.property.le _)

/-- Slotwise domination in every field limit, with arbitrary signs of the smaller windows. -/
theorem abs_mixedMoment_le {ι : Type} {L : Filter ι} [L.NeBot] {R : ι → Scale} {s : ι → ℝ}
    (hp : HasPositiveSpinMoments ν)
    (hl : HasFieldLimit L (fun k => ν.map (fun σ => s k • fluctuation 0 (R k) σ)) μ)
    (l : Fin n → Fin N) (f g : Fin n → RealTest) (hg : ∀ i, HasCompactSupport (⇑(g i)))
    (h : ∀ i x, |f i x| ≤ g i x) :
    |mixedMoment μ (fun i => componentTest (l i) (f i))| ≤
      |mixedMoment μ (fun i => componentTest (l i) (g i))| :=
  le_of_tendsto_of_tendsto' (hl.2 n _).2.2.abs (hl.2 n _).2.2.abs
    fun k => abs_mixedMoment_le_at_scale hp (R k) (s k) l f g hg h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
