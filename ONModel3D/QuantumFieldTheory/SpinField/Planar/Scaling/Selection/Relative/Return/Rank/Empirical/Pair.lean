module

public import ONModel3D.StatisticalMechanics.LayerChain.Marginal
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Region
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! Write a finite Gibbs marginal on disjoint true-spin blocks
using the corresponding product Haar reference. The positive
continuous density has the expected pointwise marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open StatisticalMechanics MeasureTheory Filter Finset
open StatisticalMechanics.PhaseDiagram (joinSpins joinSpins_left joinSpins_right joinSpins_preserving)
open StatisticalMechanics.LayerChain (continuous_joinSpins eq_of_density_tests)
open StatisticalMechanics.LayerBridge.Surface (InRegion)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

variable {N : ℕ+} {β : ℝ} {Ω A B : Finset Site} (ν : ProbabilityMeasure (SpinConfiguration N))

def join (h : Disjoint A B) : (Pattern N A × Pattern N B) ≃ᵐ Pattern N (A ∪ B) :=
  joinSpins N (Equiv.Finset.union A B h)

theorem continuous_join (h : Disjoint A B) : Continuous (join (N := N) h) :=
  continuous_joinSpins _

theorem join_read (h : Disjoint A B) (σ : SpinConfiguration N) :
    join h (read A σ,read B σ) = read (A ∪ B) σ := by
  funext i
  let e := Equiv.Finset.union A B h
  obtain ⟨j|j,rfl⟩ := e.surjective i
  · change joinSpins N e (read A σ,read B σ) (e (.inl j)) = _
    rw [joinSpins_left]
    rfl
  · change joinSpins N e (read A σ,read B σ) (e (.inr j)) = _
    rw [joinSpins_right]
    rfl

def pairDensity (β : ℝ) (h : Disjoint A B) : C(Pattern N A × Pattern N B,ℝ) :=
  (windowDensity N (A ∪ B) (β,ν)).comp ⟨join h,continuous_join h⟩

theorem pair_positive (h : Disjoint A B) (x : Pattern N A × Pattern N B) :
    0 < pairDensity ν β h x :=
  windowDensity_pos β ν (join h x)

theorem pair_integral (hν : InRegion β Ω ν) (hA : A ⊆ Ω) (hB : B ⊆ Ω) (h : Disjoint A B)
    {F : Pattern N A × Pattern N B → ℝ} (hF : Measurable F) :
    (∫ σ, F (read A σ,read B σ) ∂ν.toMeasure) =
      ∫ x, F x * pairDensity ν β h x ∂(reference N A).prod (reference N B) := by
  let j := join (N := N) h
  let G := F ∘ j.symm
  have hG : Measurable G := hF.comp j.symm.measurable
  have he (σ : SpinConfiguration N) : G (read (A ∪ B) σ) = F (read A σ,read B σ) := by
    change F (j.symm (read (A ∪ B) σ)) = _
    rw [← join_read h σ]
    exact congrArg F (j.symm_apply_apply _)
  simp_rw [← he]
  change (∫ σ, G (fun i => σ i.val) ∂ν.toMeasure) = _
  rw [integral_window (hν _ (Finset.union_subset hA hB)).window hG]
  refine ((joinSpins_preserving N (Equiv.Finset.union A B h)).integral_comp'
    (fun x => G x * windowDensity N (A ∪ B) (β,ν) x)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  change F (j.symm (j x)) * windowDensity N (A ∪ B) (β,ν) (j x) = _
  rw [j.symm_apply_apply]
  rfl

theorem pair_marginal_left (hν : InRegion β Ω ν) (hA : A ⊆ Ω) (hB : B ⊆ Ω) (h : Disjoint A B)
    (x : Pattern N A) :
    (∫ y, pairDensity ν β h (x,y) ∂reference N B) = windowDensity N A (β,ν) x := by
  let p := pairDensity ν β h
  have hc : Continuous (fun x => ∫ y, p (x,y) ∂reference N B) := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := reference N B) (f := fun x y => p (x,y)) p.continuous isCompact_univ
  have : (reference N A).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥A => sphereLaw N)
  refine congrFun (eq_of_density_tests (reference N A) hc (windowDensity N A (β,ν)).continuous ?_) x
  intro F
  rw [← integral_window (hν _ hA).window F.continuous.measurable]
  have he := pair_integral ν hν hA hB h (F.continuous.measurable.comp measurable_fst)
  change (∫ σ, F (fun i => σ i.val) ∂ν.toMeasure) =
    ∫ x, F x.1 * p x ∂(reference N A).prod (reference N B) at he
  rw [integral_prod (fun x => F x.1 * p x)
    (((F.continuous.comp continuous_fst).mul p.continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _))] at he
  simpa only [Function.comp_apply,integral_const_mul] using he.symm

theorem pair_marginal_right (hν : InRegion β Ω ν) (hA : A ⊆ Ω) (hB : B ⊆ Ω) (h : Disjoint A B)
    (y : Pattern N B) :
    (∫ x, pairDensity ν β h (x,y) ∂reference N A) = windowDensity N B (β,ν) y := by
  let p := pairDensity ν β h
  have hc : Continuous (fun y => ∫ x, p (x,y) ∂reference N A) := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := reference N A) (f := fun y x => p (x,y)) (p.continuous.comp continuous_swap) isCompact_univ
  have : (reference N B).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥B => sphereLaw N)
  refine congrFun (eq_of_density_tests (reference N B) hc (windowDensity N B (β,ν)).continuous ?_) y
  intro F
  rw [← integral_window (hν _ hB).window F.continuous.measurable]
  have he := pair_integral ν hν hA hB h (F.continuous.measurable.comp measurable_snd)
  change (∫ σ, F (fun i => σ i.val) ∂ν.toMeasure) =
    ∫ x, F x.2 * p x ∂(reference N A).prod (reference N B) at he
  rw [integral_prod_symm (fun x => F x.2 * p x)
    (((F.continuous.comp continuous_snd).mul p.continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _))] at he
  simpa only [Function.comp_apply,integral_const_mul] using he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
