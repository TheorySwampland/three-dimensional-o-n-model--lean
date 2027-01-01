module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Price
import Mathlib.Tactic.Positivity

/-! Select a legal ordinary family in the chart facing the cap.
The position constraint of each selected item refers to one old
branch, including when that branch contains a nested chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open Finset Network Network.Flow Network.Flow.Mark
open Spherical Spherical.Mixed Spherical.Mixed.Terminal
open Speed.Depth.Radial.Magnetic.Word
open Real (exp)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {g : Graph} {w : Atlas.Space}
    {b : Book κ} {L : Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}
    {d K H M C a P δ s η R r : ℝ} {v : Network.Flow.Family}

structure Selected (F : Frame κ) (g : Graph) (w : Atlas.Space) (K : ℝ)
    (v : Network.Flow.Family) : Prop where
  legal : Legal F.protect F.ratio.val v.2
  tuned : F.Tuned v
  held : ∀ i, ∃ j, Held F ((g.place w).2 j) (v.2 i)
  route : Route F.ratio.val (16*K) (g.place w) v

omit [Fintype κ] in
theorem Selected.gap (h : Selected F g w K v)
    (hk : 0 < 16*K) (hs : g.Safe F.ratio.val w) (hz : ‖w‖ = 1)
    (hR : 0 < R) (hf : ∀ i, dist (g.point i) (-w) ≤ R) (hr : 0 ≤ r) :
    gaps v.2 r ≤ (16*K)^3 * (8^3*g.gap R + supplement (16*K*r*R)) :=
  (h.route.based.gap hk hr).trans (mul_le_mul_of_nonneg_left
    (chart_gap hs F.ratio_ge hz hR hf (mul_nonneg hk.le hr)) (pow_nonneg hk.le _))

local notation "χ" => AddMonoidHom.id ℝ
local notation "amount" => Pocket.enough F K M C H P a δ

set_option maxHeartbeats 1200000 in
theorem select (h : Pocket.Setup g w F d) (hm : Pocket.Domain g F d (16*K) s)
    (c : Pocket.Cost b L D F χ w K C H M a P δ) (hη : 0 < η)
    (O : Space ℝ →ₗ[ℝ] ℝ) (ho : ∀ x y, Same L x y → O x = O y)
    {T : ℝ} (ht : 0 ≤ T)
    (he : ∀ v, Selected F g w K v → ‖O (b.state L D F v)‖ ≤ fee C a v*T) :
    ‖O (g.state w b L D F)‖ ≤
      ((1+2/η)^g.word.1 * exp (η*count g.word.2)) *
      (((amount)^g.word.1 * a^count g.word.2 * exp (Pocket.charge K δ*g.gap s))*T) := by
  obtain ⟨y,⟨U,hU,q,v,hl,hv,hw,hy,hq⟩,hp⟩ := Pocket.root b L D h hm c O
  have hh : Selected F g w K v := by
    refine ⟨hl,hv,fun i => ?_,fun i => ?_⟩
    · obtain ⟨j,_,hj⟩ := hw i
      exact ⟨g.index w j,hj.1.1⟩
    obtain ⟨j,_,hj⟩ := hw i
    exact hj.1.2
  refine hp.trans (mul_le_mul (arity hη g.word) ?_ (norm_nonneg _) (by positivity))
  change ‖O y‖ ≤ _
  rw [ho _ _ hy,map_smul,smul_eq_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_left (he v hh) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  have hs := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hU.covered.bound hU.valid s) c.nonneg)
  have hc := zero_lt_one.trans_le (c.rate.large.trans c.base)
  have ha := c.rate.positive
  exact mul_le_mul_of_nonneg_right
    (hq.trans (mul_le_mul_of_nonneg_left hs (by positivity))) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end
