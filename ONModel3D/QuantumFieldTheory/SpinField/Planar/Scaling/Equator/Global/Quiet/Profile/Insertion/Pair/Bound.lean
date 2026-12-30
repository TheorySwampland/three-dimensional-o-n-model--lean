module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Full
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At fixed physical separation a single outer charge controls
each smaller insertion. The cost of a change stops at the larger
of the two small holes, even if the other end has a different size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Price (Paid)

variable {F : Frame} {T : Rate F.ν} {B C a r x l b d σ K H u v : ℝ}
    {P : Pricing F.ν B} {z : Site} {f ω : Point 2 → ℝ}

def endpointCost (F : Frame) {B : ℝ} (P : Pricing F.ν B) (T : Rate F.ν)
    (C K H σ a r x b d : ℝ) (ω : Point 2 → ℝ) (z : Site) :=
  Short.cost P T C K H σ a r x d (F.correction b z ω)

def changeCost (F : Frame) {B : ℝ} (P : Pricing F.ν B) (T : Rate F.ν)
    (C K H σ a r x d v : ℝ) :=
  Short.fee P T C K H σ * Short.residual T a r x d * (v/d)^(σ/2)

theorem Chain.endpoint (h : F.Chain T C a r x l b)
    (hl : F.Ready P l) (hd : T.margin*b = d) (hs : 8*d ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hr : r ≤ σ/2) (hx : 0 ≤ x) (he : exp (-(x/8)) ≤ l)
    (hρ : F.ρ ≤ l^2) (hk : Edge K) (hK : 0 < K)
    (hf : PositiveSource f B) (hH : 0 ≤ H)
    (hh : ∀ y, dist y (F.position z) ≤ 34*b →
      |f y - f (F.position z)| ≤ H * dist y (F.position z)^σ)
    (ω : Point 2 → ℝ) (hu : u ∈ Icc l b) :
    Paid (F.region z d) (F.site f) (F.insert u z f ω)
      (F.endpointCost P T C K H σ a r x b d ω z) ∧
    ∀ v ∈ Icc u b, Paid (F.region z d) (F.site f) (F.insert u z f ω - F.insert v z f ω)
      (F.changeCost P T C K H σ a r x d v) := by
  have hb := (hl.positive.trans_le hu.1).trans_le hu.2
  have hu' : 8*u ≤ 1 := by linarith only [T.margin_mul hb.le,hb,hd,hs,hu.2]
  have hl' := hl.extend hu.1 hu'
  have hρ' := hρ.trans (pow_le_pow_left₀ hl.positive.le hu.1 2)
  refine ⟨(h.slice hu.1 le_rfl).paid_full hl' hu.2 hd hs hσ hr hx
    (he.trans hu.1) hρ' hk hK hf hH hh ω,fun v hv => ?_⟩
  have hv' : T.margin*v ≤ d :=
    (mul_le_mul_of_nonneg_left hv.2 (by linarith only [T.margin_ge])).trans_eq hd
  exact (h.slice hu.1 hv.2).paid_shorten hl' hv.1 hv' hs hσ hr hx
    (he.trans hu.1) hρ' hk hK hf hH (fun y hy =>
      hh y (hy.trans (mul_le_mul_of_nonneg_left hv.2 (by norm_num)))) ω

theorem pair_eq (F : Frame) (u v : ℝ) (z : Site) (f ω : Point 2 → ℝ) :
    F.pair u v z f ω = F.covariance f (F.insert u 0 f ω) (F.insert v z f ω) := rfl

theorem pair_sub {u' v' : ℝ} (hw : IsBoundedObservable (F.weight f))
    (h₁ : IsBoundedObservable (F.insert u 0 f ω)) (h₂ : IsBoundedObservable (F.insert v z f ω))
    (h₃ : IsBoundedObservable (F.insert u' 0 f ω)) (h₄ : IsBoundedObservable (F.insert v' z f ω)) :
    F.pair u v z f ω - F.pair u' v' z f ω =
      F.covariance f (F.insert u 0 f ω - F.insert u' 0 f ω) (F.insert v z f ω) +
      F.covariance f (F.insert u' 0 f ω) (F.insert v z f ω - F.insert v' z f ω) := by
  rw [pair_eq,pair_eq]
  unfold covariance
  rw [sub_mul (F.insert u 0 f ω),mul_sub (F.insert u' 0 f ω),
    Rigid.Special.Source.Insertion.mean_sub (X := F.insert u 0 f ω * F.insert v z f ω)
      (Y := F.insert u' 0 f ω * F.insert v z f ω) hw (h₁.mul h₂) (h₃.mul h₂),
    Rigid.Special.Source.Insertion.mean_sub (X := F.insert u' 0 f ω * F.insert v z f ω)
      (Y := F.insert u' 0 f ω * F.insert v' z f ω) hw (h₃.mul h₂) (h₃.mul h₄),
    Rigid.Special.Source.Insertion.mean_sub hw h₁ h₃,
    Rigid.Special.Source.Insertion.mean_sub hw h₂ h₄]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
