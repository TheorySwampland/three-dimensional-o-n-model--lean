module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Product

/-! Interpolate the unweighted measured difference on the original small lower ball, then compare the two weighted jets on the larger common ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1300000

open Filter Asymptotics Finset Meet
open Lag.Recenter (radius room room_positive pay_room positive included weighted
  weighted_bound weighted_jet scaled_cut pay_radius)
open Meet.Green (Controlled)
open Selection.Path
open Selection.Path.Series (Family)
open Selection.Path.Move (Agree Translates)
open Actual.Update.Power (weightCost)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a b : σ → ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P Q : Family σ X ℝ} {d : σ → X}

def Small (f : Filter σ) (b : σ → ℝ) (d : σ → X) (P Q : Family σ X ℝ) : Prop :=
  ∀ N : ℕ, ∀ᶠ m : ℕ in atTop, ∀ᶠ u in f, ∀ y : X, ‖y‖ ≤ b u →
    ‖(Q u).partialSum (m+1) y - (P u).partialSum (m+1) (d u+y)‖ ≤ b u^N

theorem Small.weight (h : Small f b d P Q) (ha : PositiveScale f a) :
    Small f b d (weighted a P) (weighted a Q) := by
  intro N
  filter_upwards [h N] with m hm
  filter_upwards [hm,ha.pos,ha.zero.eventually_le_const one_pos] with u hu hp hs y hy
  change ‖jet (weighted a Q) m (fun _ => y) u -
    jet (weighted a P) m (fun i => d i+y) u‖ ≤ _
  rw [weighted_jet,weighted_jet,← smul_sub,norm_smul,Real.norm_of_nonneg hp.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (hu y hy)

theorem Small.translate (h : Small f b d P Q) (hb : PositiveScale f b) :
    Translates f b d P Q := by
  refine Translates.of_normalized ?_
  intro k N
  filter_upwards [h (N+k),eventually_ge_atTop k] with m hm hk
  apply IsBigO.of_bound ((m+1:ℝ)^k * weightCost m k)
  filter_upwards [tendsto_fst.eventually hm,tendsto_fst.eventually hb.pos] with t ht hs
  rw [Real.norm_of_nonneg (pow_pos hs N).le]
  have hd : ‖Move.direction t‖ ≤ 1 := by
    by_cases h : t.2 = 0
    · simp [Move.direction,h]
    exact (NormedSpace.norm_normalize h).le
  refine extract_bound (Q t.1 - Move.rebase P d m t.1) (Move.direction t) hk (b t.1) hs hd ?_
  intro y hy
  have he := Move.rebase_jet P d (fun _ => y) m t.1
  have hh := ht y hy
  change ‖(Q t.1).partialSum (m+1) y - jet P m (fun i => d i+y) t.1‖ ≤ _ at hh
  rw [← he] at hh
  simpa only [jet,FormalMultilinearSeries.partialSum,FormalMultilinearSeries.sub_apply,
    _root_.sub_apply,sum_sub_distrib] using hh

theorem Small.evaluate (h : Small f b d P Q) (ha : PositiveScale f a)
    (hb : PositiveScale f b) (hba : b =O[f] room a) (hd : d =O[f] b)
    (hp : Controlled f (radius a) P) (hq : Controlled f (radius a) Q)
    {y : ℕ → σ → X} (hy : ∀ m, y m =O[f] room a) :
    Agree f a (fun m => jet Q m (y m)) (fun m => jet P m (d+y m)) := by
  have ht := ((h.weight ha).translate hb).of_scale hba
  intro N
  filter_upwards [ht.evaluate (weighted_bound ha hp) (weighted_bound ha hq)
    (room_positive ha).zero (hd.trans_tendsto hb.zero) tendsto_id
    (y := y) (.of_forall hy) (4*(N+1))] with m hm
  apply scaled_cut ha
  refine (hm.trans (pay_room ha (N+1))).congr_left fun u => ?_
  change jet (weighted a Q) m (y m) u - jet (weighted a P) m (d+y m) u = _
  rw [weighted_jet,weighted_jet,smul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
