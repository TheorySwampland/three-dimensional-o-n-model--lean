module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Projection
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Distance
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Result

/-! The local move in the original frame changes a spin projection by at most 8/C and a center by at most 3. The joint center ball is preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.LocalPath

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Index)
open Leaf (Side corner)
open Five.Angular (Flow)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open LeeYang (prior)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C δ θ : ℝ}

theorem center_le {q : Base N V E} {e : E} (hC : 1 ≤ C) (hq : Fill.InBall C q.2 e) (p : Bool) :
    ‖q.2 (e,p)‖ ≤ C :=
  (sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans hC)).mp
    ((Disc.coord_sq_le (fun l => q.2 (e,l)) p).trans hq)

variable [DecidableEq V] [DecidableEq E] (G : Graph N V E)
  {q : Base N V E} {j : Spot.Site V E} {i : Side E}

theorem value_off (C δ θ : ℝ) (neg : Bool) {k : Spot.Site V E} (hk : k ≠ j)
    (q : Base N V E) (p : Bool) :
    Spot.value G k (Spot.move G C δ θ neg j q) p = Spot.value G k q p := by
  cases k <;> cases j <;> simp_all [Spot.move, Spot.value, Spot.row, Spot.single, Stream.Graph.A]

theorem move_ball (h : Spot.Allow C δ) (θ : ℝ) (neg : Bool) (j : Spot.Site V E)
    {e : E} (hq : Fill.InBall C q.2 e) :
    Fill.InBall C (Spot.move G C δ θ neg j q).2 e := by
  by_cases he : Sum.inr e = j
  · subst j
    have hb := (Disc.ball_lift C h.pos h.half θ neg (fun p => q.2 (e,p))).mpr hq
    rwa [← Spot.at_center G e q C δ θ neg] at hb
  have ha (p : Bool) : (Spot.move G C δ θ neg j q).2 (e,p) = q.2 (e,p) :=
    value_off G C δ θ neg he q p
  rwa [Fill.InBall, ha, ha]

theorem spin_sub (h : Spot.Allow C δ)
    (hl : Spot.level G C j (Rotation.turn G θ q) ≤ Spot.size C) (neg : Bool) (v : V) :
    ‖G.A q.1 v true - G.A (Spot.move G C δ θ neg j q).1 v true‖ ≤ 8/C := by
  have hc := zero_lt_one.trans_le h.one
  by_cases hv : Sum.inl v = j
  · subst j
    have hl' := Spot.small G h.one (.inl v) hl
    rw [Spot.scale, Sum.elim_inl, mul_one] at hl'
    rw [norm_sub_rev]
    change ‖coord G.a G.b ((Spot.move G C δ θ neg (.inl v) q).1 v) -
      coord G.a G.b (q.1 v)‖ ≤ _
    rw [Spot.at_spin]
    exact Push.undo_first_sub G.axes h.pos h.half h.one h.small θ neg (q.1 v) hl'
  have he : G.A (Spot.move G C δ θ neg j q).1 v true = G.A q.1 v true :=
    value_off G C δ θ neg hv q true
  rw [he,sub_self,norm_zero]
  positivity

theorem center_sub (h : Spot.Allow C δ)
    (hl : Spot.level G C j (Rotation.turn G θ q) ≤ Spot.size C) (neg : Bool)
    {e : E} (hq : Fill.InBall C q.2 e) :
    ‖q.2 (e,true) - (Spot.move G C δ θ neg j q).2 (e,true)‖ ≤ 3 := by
  by_cases he : Sum.inr e = j
  · subst j
    have hl' := Spot.small G h.one (.inr e) hl
    have hc := zero_lt_one.trans_le h.one
    rw [Spot.scale, Sum.elim_inr, div_mul_cancel₀ _ hc.ne'] at hl'
    rw [norm_sub_rev, show _ = _ from congrFun (Spot.at_center G e q C δ θ neg) true]
    exact Disc.close_lift h.one h.pos h.half h.small θ neg (fun p => q.2 (e,p)) hq hl' true
  have ha : (Spot.move G C δ θ neg j q).2 (e,true) = q.2 (e,true) :=
    value_off G C δ θ neg he q true
  rw [ha,sub_self,norm_zero]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.LocalPath
end
