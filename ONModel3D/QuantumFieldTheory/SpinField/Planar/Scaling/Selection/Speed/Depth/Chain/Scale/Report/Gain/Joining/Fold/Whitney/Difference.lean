module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Lipschitz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Reversion
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Compare two small real arguments of a local update. Subtract the identity before using the vanishing derivative, so the loss per edge is bounded in both directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Filter Asymptotics Finset
open Meet (jet PositiveScale BoundedCoeff window)
open Meet (rate)
open Meet.Green (Controlled Slow rate_small slow_of_bound rate_pos)
open Meet.Trajectory (Growth Position layer)
open Meet.Resolvent (Sequence)
open Selection.Path (bounded_reindex)
open Selection.Path.Series (Family)
open Lag.Recenter (room included pay_radius)
open scoped Topology

variable {X E Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l : Filter ℕ} {w : ℕ → ℝ} {k N : ℕ} {τ : ℕ → ℕ} {x z : ℕ → X}
    {i : ℕ → ℤ} {H : Family ℕ X X}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}

open Meet.Posterior (first)
open Selection.Path.Series (bounded_sub)
open Selection.Path.Move (id_jet)

theorem from_identity (hw : PositiveScale l w) (hb : BoundedCoeff l H)
    (ht : Tendsto (fun s => Meet.Posterior.first (H s)) l (𝓝 1))
    (hx : x =O[l] room w) (hz : z =O[l] room w) (hk : 1 ≤ k) :
    ∀ᶠ s in l, ‖(jet H k x s - x s) - (jet H k z s - z s)‖ ≤ (1/2)*‖x s - z s‖ := by
  let L : Family ℕ X X := fun _ => FormalMultilinearSeries.id ℝ X 0
  have hL : BoundedCoeff l L := fun n =>
    isBigO_const_const ((FormalMultilinearSeries.id ℝ X 0) n) one_ne_zero _
  have he (v : ℕ → X) (s : ℕ) : jet (H-L) k v s = jet H k v s - v s := by
    have hr : jet L k v s = v s := id_jet (v s) hk
    refine Eq.trans ?_ (congrArg (jet H k v s - ·) hr)
    simp only [Meet.jet_eq_sum,Meet.term,Pi.sub_apply,FormalMultilinearSeries.sub_apply,
      _root_.sub_apply,sum_sub_distrib]
  have hu := Lag.Recenter.jet_small hw (bounded_sub hb hL) (tail_linear ht) hx hz hk
  filter_upwards [hu.bound (half_pos one_pos)] with s hs
  rwa [he,he] at hs

omit [NormedSpace ℝ X] in
theorem two_sided {u v u' v' g g' a b c : X} {r : ℝ}
    (ha : ‖a-u'‖ ≤ r) (hb : ‖b-v'‖ ≤ r) (hc : ‖c-(g'+b)‖ ≤ r)
    (hd : ‖(a-u)-(c-(g+v))‖ ≤ (1/2)*‖u-(g+v)‖) :
    ‖u'-(g'+v')‖ ≤ 2*‖u-(g+v)‖ + 6*r ∧
    ‖u-(g+v)‖ ≤ 2*‖u'-(g'+v')‖ + 6*r := by
  let e := u-(g+v)
  let e' := u'-(g'+v')
  have h : ‖e'-e‖ ≤ (1/2)*‖e‖ + (r+r+r) := by
    rw [show e'-e = ((a-u)-(c-(g+v))) + ((u'-a)+(b-v')+(c-(g'+b))) by
      unfold e e'; abel]
    exact (norm_add_le ..).trans (add_le_add hd ((norm_add_le ..).trans
      (add_le_add ((norm_add_le ..).trans (add_le_add ((norm_sub_rev ..).le.trans ha) hb)) hc)))
  have h₁ : ‖e'‖ ≤ ‖e'-e‖ + ‖e‖ :=
    (norm_le_norm_sub_add _ _)
  have h₂ : ‖e‖ ≤ ‖e'-e‖ + ‖e'‖ := by rw [norm_sub_rev e' e]; exact norm_le_norm_sub_add e e'
  change ‖e'‖ ≤ 2*‖e‖ + 6*r ∧ ‖e‖ ≤ 2*‖e'‖ + 6*r
  constructor <;> linarith only [h,h₁,h₂,norm_nonneg e,norm_nonneg (a-u'),ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
