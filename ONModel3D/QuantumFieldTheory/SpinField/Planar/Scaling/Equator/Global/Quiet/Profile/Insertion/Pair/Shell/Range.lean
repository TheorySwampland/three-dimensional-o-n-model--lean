module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One local configuration of the two corrected holes. The
only magnetic input here is the unit count. All field assumptions
are on the original source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

open Shell (δ)
variable {ν : State} {F : Frame} {B C a q x l u v H G r : ℝ} {g : Primitive.Control}
    {S : Shell F.ν B g} {f ω : Point 2 → ℝ} {z : Site}

structure Near (F : Frame) {B : ℝ} {g : Primitive.Control}
    (S : Shell F.ν B g) (C a q x l u v r H G : ℝ) (f ω : Point 2 → ℝ) : Prop where
  chain : F.Chain S.T C a q x l 1
  ready : F.Ready S.P l
  rate : q ≤ S.η
  slow : q ≤ S.σ/2
  time : 0 ≤ x
  inner : exp (-(x/8)) ≤ l
  signal : exp (-(x/8)) ≤ a
  smooth : F.ρ ≤ l^2
  source : PositiveSource f B
  holder : 0 ≤ H
  oscillation : ∀ z : Site, ‖F.position z‖ ≤ 2*r → ∀ y, dist y (F.position z) ≤ 34*S.μ →
    |f y - f (F.position z)| ≤ H * dist y (F.position z)^S.σ
  count : ∀ z : Site, ‖F.position z‖ ≤ 2*r → |F.correction 1 z ω| ≤ G*a
  radius : r ∈ Ioc (0:ℝ) 1
  first : u ∈ Icc l (S.μ*r)
  second : v ∈ Icc l (S.μ*r)
  volume : S.W*r ≤ 1/8
  large : (S.N:ℝ) ≤ δ*r*exp F.t
  start : S.E.N ≤ Count.inner (exp F.t) r

namespace Near

variable (h : F.Near S C a q x l u v r H G f ω)

include h

theorem range : S.μ*r ∈ Icc l r :=
  ⟨h.first.1.trans h.first.2,mul_le_of_le_one_left h.radius.1.le
    (S.fraction.2.trans (by unfold δ; norm_num))⟩

theorem start_point : F.Transition S.T (S.μ*r) (S.μ*r) C a q x := by
  have he := h.range
  have hp := h.ready.positive.trans_le he.1
  exact h.chain _ ⟨he.1,he.2.trans h.radius.2⟩ _ ⟨le_rfl,by linarith only [hp]⟩

theorem standard : F.Transition S.T r r C a q x :=
  h.chain r ⟨h.range.1.trans h.range.2,h.radius.2⟩ r ⟨le_rfl,by linarith only [h.radius.1]⟩

theorem gap : δ*r ∈ Ioc (0:ℝ) (1/8) := by
  unfold δ
  exact ⟨mul_pos (by norm_num) h.radius.1,by linarith only [h.radius.2]⟩

theorem frame_ready : F.Ready S.P (S.W*r) := by
  have h₁ := mul_le_mul_of_nonneg_right S.wide.2 h.radius.1.le
  exact h.ready.extend ((h.range.1.trans h.range.2).trans
    (by linarith only [h₁,h.radius.1])) (by linarith only [h.volume])

theorem separated (hz : r ≤ ‖F.position z‖) : F.Pairing f z (δ*r) (δ*r) S.D := by
  have ht := h.start_point.prepared.room
  have hb : S.μ*r*exp F.t ≤ δ*r*exp F.t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right S.fraction.2 h.radius.1.le) (exp_pos _).le
  exact pairing S.P.free h.ready.smooth h.source.toCompactSource h.source.nonneg S.separate
    h.large (by linarith only [ht,hb]) (by unfold δ; linarith only [hz])

theorem wall_price : RadiusBound r (64^4*C*a) (-(3+S.η))
    (prediction F.A (Count.inner (exp F.t) r)) := by
  have he : F.Transition S.T (1*r) (1*r) C a q x := by simpa using h.standard
  simpa using he.scalar_bound (μ := 1) h.radius ⟨one_pos,le_rfl⟩ h.rate

theorem at_origin : ‖F.position 0‖ ≤ 2*r := by
  rw [position_zero,norm_zero]
  linarith only [h.radius.1]

theorem single (hz : ‖F.position z‖ ≤ 2*r) {t : ℝ} (ht : t ∈ Icc l (S.μ*r)) :
    |F.mean f (F.insert t z f ω)| ≤ meanUnit S.P S.T C S.K H S.σ G S.η S.μ δ*a := by
  have hu := mul_le_of_le_one_right S.fraction.1.le h.radius.2
  exact h.chain.mean_bound h.ready ⟨S.fraction.1,S.fraction.2.trans (by unfold δ; norm_num)⟩
    S.ratio (by unfold δ; norm_num) S.holder h.rate S.small.1 h.slow h.time h.inner h.signal
    h.smooth S.edge S.edge_pos h.source h.holder (h.oscillation _ hz) (h.count _ hz)
    ⟨ht.1,ht.2.trans hu⟩

end Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
