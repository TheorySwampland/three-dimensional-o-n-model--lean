module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Continue
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import UniqueCFT.Field.AnalyticGeometry

/-! Read inversion in either direction. A separated tensor only sees
points off the diagonal. Conversely probability bumps inside an open
patch give the pointwise identity needed for analytic continuation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision Filter MeasureTheory QFTInfra.Foundation
open UniqueCFT.Kelvin (Good positions inv_bijective)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {T : RealTest →ₗ[ℝ] RealTest}
    {δ : ℝ} {n : ℕ} {V : Set (Point 2)}

theorem Acts.separate (ht : Acts δ T) {f : Fin n → RealTest} (hf : ∀ i, Good (f i))
    (hd : Separate f) : Separate (T ∘ f) :=
  fun i j hij => (Set.disjoint_image_of_injective inv_bijective.1 (hd hij)).mono
    (ht.support (hf i)) (ht.support (hf j))

theorem reading_pull (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (ht : Acts δ T) (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (hf : ∀ i, Good (f i)) (hd : Separate f) :
    RealWord μ l (T ∘ f) = integrate (pull δ (K n l)) f := by
  exact (reading hm hk l (T ∘ f) (fun i => (ht.good (hf i)).1) (ht.separate hf hd)).trans
    (ht.integrate_pull _ f hf)

theorem invariant (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (ht : Acts δ T) (hc : Conformal K δ) : Invariant μ T := by
  intro n l f hf hd
  rw [reading_pull hm hk ht l f hf hd, reading hm hk l f (fun i => (hf i).1) hd]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : ∏ i, f i (x i) = 0
  · rw [h,mul_zero,mul_zero]
  have hs (i) : x i ∈ tsupport ⇑(f i) :=
    subset_tsupport _ (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _))
  have hz : Away x := fun i => (hf i).nonzero (hs i)
  have hi : Function.Injective x := by
    intro i j e
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) (hs i) (e.symm ▸ hs j)
  have he : K n l (positions x) = weight δ x * K n l x := (hc n l x hi).2 hz
  rw [pull,he,← mul_assoc,weight_cancel δ hz,one_mul]

private theorem bumps_inside (ho : IsOpen V) {x : Config 2 n} (hx : ∀ i, x i ∈ V) :
    ∀ᶠ j in atTop, ∀ i, tsupport ⇑(Split.bump (x i) j) ⊆ V := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hx i))
  filter_upwards [Rotation.radius_tendsto.eventually_le_const hr] with j hj
  exact (closure_minimal ((Split.bump_at (x i) j).mono hj).support
    Metric.isClosed_closedBall).trans hb

theorem transport (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (ha : Analytic K) (ht : Acts δ T) (ho : IsOpen V) (hne : V.Nonempty) (hz : 0 ∉ V)
    (he : ∀ {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest),
      (∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ V) →
      RealWord μ l f = RealWord μ l (T ∘ f))
    (hs : Similar K δ) : Conformal K δ := by
  refine continue_pull ha ho hne hz ?_ hs
  intro n l x hi hx
  let F (j : ℕ) (i : Fin n) := Split.bump (x i) j
  have hb (j i) : IsUnitBumpAt (F j i) (x i) (Rotation.radius j) := Split.bump_at _ _
  let U := {y : Config 2 n | Function.Injective y} ∩ {y | ∀ i, y i ∈ V}
  have hu : IsOpen U := by
    refine (UniqueCFT.isOpen_distinct_config n).inter ?_
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => ho.preimage (continuous_apply i)
  have hc : ContinuousOn (pull δ (K n l)) U := fun y hy =>
    (pull_continuous ha δ l hy.1 (fun i e => hz (e ▸ hy.2 i))).continuousWithinAt
  have hf := word_limit hm hk l hi (F := F) Rotation.radius_tendsto hb
  have hp := integrate_limit_open hu hc (show x ∈ U from ⟨hi,hx⟩)
    (F := F) Rotation.radius_tendsto hb
  refine tendsto_nhds_unique (hf.congr' ?_) hp
  filter_upwards [bumps_inside ho hx, eventually_separate hi (F := F) Rotation.radius_tendsto hb]
    with j hj hd
  have hg (i) : Good (F j i) := ⟨(hb j i).hasCompactSupport,fun h => hz (hj i h)⟩
  exact (he l (F j) (fun i => ⟨(hg i).1,hj i⟩)).trans (reading_pull hm hk ht l _ hg hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
