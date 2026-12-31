module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Cost.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Visit.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two concrete conclusions at one visit, with the same
normalization for pointwise and integrated tests. The constant
is independent of the two local source bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

open Critical Filter Rigid.Special.WallFilter
open Shell (δ)
open scoped Topology

variable {ν : State} {F : Frame} {B C a q l u H G p r d M T L : ℝ}
    {g : Primitive.Control} {S : Shell F.ν B g} {f ω : Point 2 → ℝ}
    {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}

open MeasureTheory

def NearExchange (F : Frame) {B : ℝ} {g : Primitive.Control} (S : Shell F.ν B g)
    (M a l K p : ℝ) : Prop :=
  ∀ R ≥ (1:ℝ), ∀ H G : ℝ, |H| ≤ R → |G| ≤ R →
  ∀ f ω, F.PairSource S M p H G f ω → ∀ u ≥ l, ∀ r, u ≤ S.μ*r → S.W*r ≤ 1/8 →
    (∀ z, ‖F.position z‖ ∈ Icc r (2*r) →
      |F.pair u l z f ω - ∫ σ, F.interaction z σ ∂F.ν.toMeasure| ≤
        K*R^2*a^2*r^(-5+S.η)) ∧
    (∀ d ≥ r, S.W*d ≤ 1/8 → ∀ n W, F.RadialWindow n r d W → ∀ i,
      |∑ z ∈ box n, F.ringMoment W i z * F.pair u l z f ω| ≤ K*R^2*a^2*d^S.η)

theorem Shell.exchange (S : Shell ν B g) (C : ℝ) :
    ∃ K > (0:ℝ), ∀ {F : Frame} (hν : F.ν = ν) {M a q l p L T : ℝ}
      {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)},
      F.PairWindow (hν.symm ▸ S) M a q l C p L →
      Primitive.Access g F.ν Y O T → T ≤ L → (∀ t ∈ Icc L F.t, Y t ∈ O) →
      F.NearExchange (hν.symm ▸ S) M a l K p := by
  obtain ⟨K,hK,hc⟩ := S.cost_bound g.cost C
  have h₀ := dyadicCost_ge S.small.1
  have h₁ := zero_lt_one.trans_le h₀
  refine ⟨K*dyadicCost S.η,mul_pos hK h₁,?_⟩
  intro F hν M a q l p L T Y O h hg ht hy
  subst ν
  change F.PairWindow S M a q l C p L at h
  intro R hR H G hH hG f ω hf u hu r hr hw
  have hr' := pos_of_mul_pos_right (h.ready.positive.trans_le (hu.trans hr)) S.fraction.1.le
  obtain ⟨he,hp⟩ := hc R hR H G hH hG
  constructor
  · intro z hz
    have h₂ := he.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK.le h₀)
      (sq_nonneg _))
    exact (h.even hf hu hr hw hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)) (rpow_nonneg hr'.le _))
  intro d hd hd' n W hW i
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg a)) h₁.le
  exact (h.sum hf hu hr hd hd' hg ht hy hW i).trans
    (mul_le_mul_of_nonneg_right (h₂.trans_eq (by ring)) (rpow_nonneg (hr'.le.trans hd) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
