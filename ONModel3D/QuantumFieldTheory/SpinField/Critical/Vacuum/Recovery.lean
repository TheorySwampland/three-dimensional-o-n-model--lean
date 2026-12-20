module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Weight
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Full Euclidean recovery from ordered compact tests. Adapted from
OSReconstruction, Chapter VI FullEuclideanRecovery and the ACRProducerPackage
(ModularPhysics contributors, Apache-2.0). The paired functional here
is the labelled moment itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open Filter QFTInfra.WickRotationReconstruction QFTInfra.WightmanAxiom
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open scoped Topology ComplexConjugate

variable {N : ℕ+} {k : ℕ} {D : Reduced N}

variable {M : MomentFamily N}

theorem realSection_on_chamber (hos : IsOSMultiplet M) (he : D.OrderedRecovery M)
    (l : Fin (k+1) → Fin N) (i : OSIIEuclideanOrderIndex 2 k)
    (f : Test 2 (k+1)) (hc : HasCompactSupport ⇑f)
    (hs : ∀ x ∈ tsupport ⇑f, x ∈ osiiEuclideanOrderRegion i) :
    (∫ x, realSection D l x * f x) = M (k+1) l f := by
  refine Eq.trans ?_ (he.chamber hos k l i f hc hs)
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport ⇑f
  · rw [(coherent_of_ordered hos he).realSection_eqOn l i (hs x hx)]
    rfl
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem realSection_ordered_product (hos : IsOSMultiplet M) (he : D.OrderedRecovery M)
    (l : Fin (k+1) → Fin N) (P : OSIIOrderedCompactProductSource 2 (k+1)) :
    (∫ x, realSection D l x * SchwartzMap.productTensor P.factors x) =
      M (k+1) l (SchwartzMap.productTensor P.factors) := by
  let i : OSIIEuclideanOrderIndex 2 k := (⟨P.rotation,P.orthogonal,P.det_one⟩,P.order)
  refine realSection_on_chamber hos he l i _
    (hasCompactSupport_productTensor P.factors P.factor_compact) ?_
  intro x hx j
  have hs := tsupport_productTensor_subset_factor_tsupport P.factors hx
  change 0 < (P.rotation.mulVec (x (P.order j.succ))) 0 -
    (P.rotation.mulVec (x (P.order j.castSucc))) 0
  exact sub_pos.mpr (P.ordered_support j.castSucc j.succ Fin.castSucc_lt_succ _ (hs _) _ (hs _))

theorem realSection_many [NeZero k] (hos : IsOSMultiplet M) (he : D.OrderedRecovery M)
    (l : Fin (k+1) → Fin N) (f : ZeroTest 2 (k+1)) :
    M (k+1) l f.val = ∫ x, realSection D l x * f.val x := by
  obtain ⟨E⟩ := (coherent_of_ordered hos he).weightedKernel l
  let L := E.pairingCLM (coincidence_nonempty k)
  let S : ZeroDiagonalSchwartz 2 (k+1) →L[ℂ] ℂ :=
    (M (k+1) l).comp (_root_.zeroDiagonalSubmodule 2 (k+1)).subtypeL
  have heq : L = S := by
    apply ContinuousLinearMap.eq_of_eq_on_dense L S
      (orderedCompactProductTensorSubmodule_dense_zeroDiagonal (d := 2) (k+1))
    intro g hg
    change g ∈ Submodule.span ℂ (orderedCompactProductTensorSet (d := 2) (k+1)) at hg
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨P,rfl⟩ := hy
      exact realSection_ordered_product hos he l P
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
    | smul _ _ _ h => rw [map_smul,map_smul,h]
  exact DFunLike.congr_fun heq.symm (⟨f.val,f.property⟩ : ZeroDiagonalSchwartz 2 (k+1))

theorem Coherent.realSection_one (h : Coherent D) (l : Fin 1 → Fin N) (x : Config 2 1) :
    realSection D l x = (D.data 0 l).kernel 0 := by
  rw [realSection,h.analytic_eq_of_reduced_mem l]
  · exact congrArg (D.data 0 l).kernel (Subsingleton.elim _ _)
  · intro i
    exact Fin.elim0 i

theorem realSection_single (hos : IsOSMultiplet M) (he : D.OrderedRecovery M)
    (l : Fin 1 → Fin N) (f : Test 2 1) :
    M 1 l f = ∫ x, realSection D l x * f x := by
  have hc := coherent_of_ordered hos he
  have : Measure.IsAddHaarMeasure (volume : Measure (Config 2 1)) :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite
  let L : Test 2 1 →L[ℂ] ℂ := (D.data 0 l).kernel 0 •
    SchwartzMap.integralCLM ℂ (volume : Measure (Config 2 1))
  have heq (g : Test 2 1) : (∫ x, realSection D l x * g x) = L g := by
    simp_rw [hc.realSection_one]
    exact integral_const_mul (μ := volume) ((D.data 0 l).kernel 0) ⇑g
  have hL : L = M 1 l := by
    apply ContinuousLinearMap.eq_of_eq_on_dense L (M 1 l) SchwartzMap.dense_hasCompactSupport
    intro g hg
    rw [← heq]
    exact realSection_on_chamber hos he l (osiiIdentityEuclideanOrderIndex 2 0) g hg
      fun _ _ i => Fin.elim0 i
  rw [heq,hL]

theorem realSection_recovers (hos : IsOSMultiplet M) (he : D.OrderedRecovery M)
    (l : Fin (k+1) → Fin N) (f : ZeroTest 2 (k+1)) :
    M (k+1) l f.val = ∫ x, analyticKernel D l (wickRotate x) * f.val x := by
  cases k with
  | zero => exact realSection_single hos he l f.val
  | succ k => exact realSection_many hos he l f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
