module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.MomentData
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalZero
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalMoment
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ClusterLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.CommonPair
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.TransverseLower

/-! A negative Laplace insertion vanishes at separated supports. The
reflection argument applies to one half-space first. Analytic propagation
moves that identity to every configuration of distinct labelled points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wick

open Critical (RealTest)

open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {μ : FieldLaw N} {n : ℕ}

/-- The properties of a centered field limit used in the Wick expansion. They do
not refer to the lattice state or to the normalization of its field. -/
structure Realized (μ : FieldLaw N) : Prop where
  data : MomentData μ
  harmonic : ∀ (b : SpinSpace N) {n : ℕ} (f : RealTest) (g : Fin n → SpinTest N),
    HasCompactSupport (⇑f) → (∀ j, HasCompactSupport (⇑(g j))) →
    (∀ x : Point 2, 0 ≤ x 0 → f x = 0) → (∀ j (x : Point 2), x 0 ≤ 0 → g j x = 0) →
    (∫ ω, ω (directionTest b (negativeLaplace f)) * (∏ j, ω (g j)) ∂μ.toMeasure) = 0
  cluster : ∀ {n m : ℕ} (f : Fin n → SpinTest N) (g : Fin m → SpinTest N),
    (∀ i, HasCompactSupport (⇑(f i))) → (∀ j, HasCompactSupport (⇑(g j))) →
    Tendsto (fun u : Point 2 => mixedMoment μ
      (Fin.append f (fun j => spatialShift (-u) (g j)))) (cocompact (Point 2))
        (𝓝 (mixedMoment μ f * mixedMoment μ g))
  centered : ∀ f : SpinTest N, (∫ ω, ω f ∂μ.toMeasure) = 0
  moment : HasLocalMoment μ

/-- All properties come from one and the same centered field limit. -/
theorem realized_of_limit {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {R : ℕ → Scale}
    (he : InfraredControl β ν) (hβ : 0 < β) (hr : IsReflectionPositiveState ν.toMeasure)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun k => ν.map (fluctuation (magnetization ν) (R k))) μ) :
    Realized μ :=
  ⟨momentData_of_limit he hβ hr hR hl,fun b _ f g => laplace_separated he hβ hr hR hl b 0 f g,
    spatial_cluster he hβ rfl hr hR hl,integral_subseq_zero he.stationary rfl hl,
    exists_local_even_bound he hβ hR hl⟩

theorem MomentData.insertion_integral (h : MomentData μ) (a : Fin n → SpinSpace N)
    (i : Fin n) (f : Fin n → RealTest) :
    h.insertion a i f = ∫ ω, ω (directionTest (a i) (negativeLaplace (f i))) *
      (subword (Finset.univ.erase i) (readings a f)).read ω ∂μ.toMeasure := by
  rw [h.insertion_apply,h.moment_apply,mixedMoment]
  apply integral_congr_ae
  filter_upwards with ω
  rw [subword_read,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [readings,laplaceTests_self]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => by
    rw [laplaceTests_other (Finset.mem_erase.mp hj).1])

theorem Realized.insertion_halfSpace (h : Realized μ) (a : Fin n → SpinSpace N)
    (i : Fin n) (f : Fin n → RealTest) (hf : ∀ j, HasCompactSupport (⇑(f j)))
    (h₁ : ∀ y : Point 2, 0 ≤ y 0 → f i y = 0)
    (h₂ : ∀ j, j ≠ i → ∀ y : Point 2, y 0 ≤ 0 → f j y = 0) :
    h.data.insertion a i f = 0 := by
  rw [h.data.insertion_integral]
  let s := Finset.univ.erase i
  refine h.harmonic _ _ (subword s (readings a f)).test (hf i) ?_ ?_ ?_
  · exact fun j => hasCompactSupport_directionTest _ (hf _)
  · exact h₁
  · intro j y hy
    let k := s.equivFin.symm j
    change directionTest (a k) (f k) y = 0
    rw [directionTest_apply,h₂ k (Finset.mem_erase.mp k.property).1 y hy,zero_smul]

theorem Realized.insertion_localZero (h : Realized μ) (a : Fin n → SpinSpace N)
    (i : Fin n) {x : Config 2 n} (hx : Function.Injective x) :
    LocalZero (h.data.insertion a i) x := by
  refine (h.data.gap_insertion a (h.data.gapAnalytic a) i).invariant.of_first i ?_ hx
  intro z hz hp
  have ht : ∀ᶠ u in 𝓝 (0 : Point 2), ∀ j,
      (j = i → (z j + u) 0 < 0) ∧ (j ≠ i → 0 < (z j + u) 0) := by
    refine eventually_all.mpr fun j => ?_
    have hc : Continuous (fun u : Point 2 => (z j + u) 0) :=
      (continuous_apply 0).comp (continuous_const.add continuous_id)
    have hl : Tendsto (fun u : Point 2 => (z j + u) 0) (𝓝 0) (𝓝 (z j 0)) := by
      simpa only [add_zero] using hc.tendsto 0
    by_cases hj : j = i
    · subst j
      filter_upwards [hl.eventually (gt_mem_nhds hz)] with u hu
      exact ⟨fun _ => hu,fun hi => (hi rfl).elim⟩
    filter_upwards [hl.eventually (lt_mem_nhds (hp j hj))] with u hu
    exact ⟨fun hi => (hj hi).elim,fun _ => hu⟩
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨δ,hδ,fun f hf hdist => ?_⟩
  have hs (j : Fin n) (y : Point 2) (hy : f j y ≠ 0) :
      (j = i → y 0 < 0) ∧ (j ≠ i → 0 < y 0) := by
    have hd : dist (y - z j) 0 < δ := by
      rw [dist_zero_right,← dist_eq_norm]
      exact hdist j y hy
    simpa only [add_sub_cancel] using H hd j
  refine h.insertion_halfSpace a i f hf (fun y hy => ?_) (fun j hj y hy => ?_)
  · by_contra hne
    exact hy.not_gt ((hs i y hne).1 rfl)
  · by_contra hne
    exact hy.not_gt ((hs j y hne).2 hj)

theorem Realized.insertion_pairwise (h : Realized μ) (a : Fin n → SpinSpace N)
    (i : Fin n) (f : Fin n → RealTest) (hf : ∀ j, HasCompactSupport (⇑(f j)))
    (hd : Pairwise fun j k => Disjoint (tsupport (⇑(f j))) (tsupport (⇑(f k)))) :
    h.data.insertion a i f = 0 := by
  apply eq_zero_of_localZero _ f hf
  intro x hx
  apply h.insertion_localZero
  intro j k he
  by_contra hj
  exact Set.disjoint_left.mp (hd hj) (hx j) (he.symm ▸ hx k)

end Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
