module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeSide

/-! Reflection invariance and reflection positivity of the limiting moments of the
joint field. Both hold at every scale, so they pass to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (Normal)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The value of a family at one scale and one configuration. -/
def evalAt (ν : ProbabilityMeasure (SpinConfiguration N)) (r : Scale) (σ : SpinConfiguration N) :
    tempered ν →+* ℝ where
  toFun A := A.val r σ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evalAt_apply (r : Scale) (σ : SpinConfiguration N) (A : tempered ν) :
    evalAt ν r σ A = A.val r σ := rfl

/-- Composition with one reflection at every scale. -/
def mirrorBy (hr : IsReflectionPositiveState ν.toMeasure) (w : Normal) :
    tempered ν →+* tempered ν :=
  pull (fun _ => w.mirror.site) fun _ => mirror_preserving hr w

variable (hβ : 0 < β) (hν : IsPhase β ν) (hJ : HasCurrentMoments β ν T) (hT : T.adjoint = -T)
  (y : SpinSpace N) (hr : IsReflectionPositiveState ν.toMeasure)

include hT in
theorem mirrorBy_field (w : Normal) (v : Test) :
    mirrorBy hr w (fieldMap hβ hν hJ y v) = fieldMap hβ hν hJ y (flip w v) := by
  apply Subtype.ext
  funext r
  ext σ
  exact jointField_mirror hT _ y w r v σ

variable (U : Ultrafilter Scale) (hU : (U : Filter Scale) ≤ atTop)

include hT hr in
theorem mean_mirror (w : Normal) {ι : Type} (s : Finset ι) (v : ι → Test) :
    mean U hU (∏ i ∈ s, fieldMap hβ hν hJ y (flip w (v i))) =
      mean U hU (∏ i ∈ s, fieldMap hβ hν hJ y (v i)) := by
  simp only [← mirrorBy_field hβ hν hJ hT y hr, ← map_prod]
  exact mean_pull U hU _ _ _

/-- A family whose observable at each scale reads finitely many sites of the closed
half-space has a nonnegative reflected square. -/
theorem mean_reflected_nonneg (w : Normal) (A : tempered ν)
    (hA : ∀ r, ∃ B : Set Site, B.Finite ∧ B ⊆ {x | 0 ≤ w.mirror.height x} ∧ DependsOn (A.val r) B) :
    0 ≤ mean U hU (A * mirrorBy hr w A) := by
  refine ge_of_tendsto' (tendsto_mean U hU _) fun r => ?_
  obtain ⟨B,hB,hs,hd⟩ := hA r
  exact mirror_positive hr w B hB hs (A.val r) ⟨(A.val r).continuous.measurable,
    (A.val r).continuous.memLp_of_hasCompactSupport (.of_compactSpace _), hd⟩

include hT hr in
theorem mean_positive (w : Normal) (I : Type) [Fintype I] {ι : Type} [Fintype ι] (a : I → ℝ)
    (s : I → Finset ι) (v : I → ι → Test) (hv : ∀ j i, Compact (v j i))
    (hp : ∀ j i b y, w.level y ≤ 0 → v j i b y = 0) :
    0 ≤ ∑ j, ∑ k, a j * a k * mean U hU ((∏ i ∈ s j, fieldMap hβ hν hJ y (v j i)) *
      ∏ i ∈ s k, fieldMap hβ hν hJ y (flip w (v k i))) := by
  let P (j : I) : tempered ν := ∏ i ∈ s j, fieldMap hβ hν hJ y (v j i)
  let A : tempered ν := ∑ j, algebraMap ℝ (tempered ν) (a j) * P j
  have hm (c : ℝ) : mirrorBy hr w (algebraMap ℝ (tempered ν) c) = algebraMap ℝ (tempered ν) c := rfl
  have hP (k : I) : mirrorBy hr w (P k) = ∏ i ∈ s k, fieldMap hβ hν hJ y (flip w (v k i)) := by
    simp only [P, map_prod, mirrorBy_field hβ hν hJ hT y hr]
  have h := mean_reflected_nonneg hr U hU w A fun r => ?_
  · refine h.trans_eq ?_
    simp only [A, map_sum, map_mul, hm, hP, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_mul_mul_comm, ← map_mul, ← Algebra.smul_def, map_smul, smul_eq_mul]
  · refine ⟨⋃ j, ⋃ i, siteSupport r (v j i), Set.finite_iUnion fun j => Set.finite_iUnion fun i =>
      finite_siteSupport (hv j i) r, Set.iUnion_subset fun j => Set.iUnion_subset fun i =>
        siteSupport_subset w r (hp j i), fun σ τ h => ?_⟩
    have he (ω : SpinConfiguration N) : evalAt ν r ω A =
        ∑ j, a j * ∏ i ∈ s j, jointField β T (magnetization ν) y r (v j i) ω := by
      refine (map_sum (evalAt ν r ω) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
      exact congrArg (a j * ·) (map_prod (evalAt ν r ω) _ _)
    change evalAt ν r σ A = evalAt ν r τ A
    rw [he, he]
    refine Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) rfl
      (Finset.prod_congr rfl fun i _ => ?_)
    exact dependsOn_joint _ y r (v j i) fun x hx =>
      h x (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨i, hx⟩⟩)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
