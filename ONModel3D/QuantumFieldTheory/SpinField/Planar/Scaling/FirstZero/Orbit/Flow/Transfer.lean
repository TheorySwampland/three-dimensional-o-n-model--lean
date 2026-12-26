module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Allowed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Mean
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Transfer

/-! Every radius in the returning family admits the same quadratic
error. Its linear term converges after averaging on the common stage,
with the old stack fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow

open Filter Collision
open Collision.Evolution (Budget BudgetAt Band Fits FitsAt Room Fresh add addAt read test step cost costAt)
open Collision.Lower (mean)
open Layers (Lowers LowersAt)
open Collision.Ring (Stack)
open Replica.Free (Legs)

section

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {q : Cycle}
  {Γ : Ring.Gauge} {c t ε m n : ℝ} {Q : BudgetAt ν z Γ} {A : Band} {S : Stack} {i j : ℕ}

theorem transfer_at (hs : FitsAt Q A S) (h : SelectedAt ν X z μ Γ q) (hQ : Ready q Q)
    (hc : Room A S c) (hd : Vertical.Dyadic c)
    (e : Bool) (hi : LowersAt q ν z Γ c i m) (hj : LowersAt q ν z Γ c j n)
    (ht : Q.M * |t| ≤ 1/16) (ht' : Q.M * |t| + S.total Q.M ≤ Q.T) (d : ℕ)
    (hε : 0 < ε) :
    ∀ᶠ p in q.spread, ∀ {P N : Legs}, Fresh A e c p.2.2 P N →
      i+j+P.length+N.length ≤ d →
      |mean p.1 (fun r => read ν z (addAt S e Γ t r) e p.2 P N i j) -
        step ν z S e p.2 P N i j m n t| ≤ costAt Q A d * t^2 + ε := by
  obtain ⟨K,hK⟩ := allowed_at q.main h.along hs hc e d
  have he : ∀ᶠ p in q.phase, ∀ {P N : Legs}, Fresh A e c p.2.2 P N →
      i+j+P.length+N.length ≤ d →
      |read ν z (addAt S e Γ t p.1) e p.2 P N i j -
        (read ν z S e p.2 P N i j +
          t * test ν z S p.2.2 P N (Vertical.markedAt e Γ p.1 p.2 i j))| ≤
            costAt Q A d * t^2 := by
    rw [Cycle.phase,eventually_curry_iff]
    filter_upwards [q.radial_pos,q.radial_zero.eventually_le_const hc.pos,
      fits_add_at q hQ hs e ht ht']
      with r hr hrc hp
    exact single_step_at q.main h.along hs hc hr hrc hp i j d
  have hmove := Lift.move_at h hc.pos hd e hi hj K
    (by positivity : 0 < ε / (|t|+1))
  have hstep := q.spread_all (P := fun r a => ∀ {P N : Legs}, Fresh A e c a.2 P N →
    i+j+P.length+N.length ≤ d →
    |read ν z (addAt S e Γ t r) e a P N i j -
      (read ν z S e a P N i j + t * test ν z S a.2 P N (Vertical.markedAt e Γ r a i j))| ≤
        costAt Q A d * t^2) he
  filter_upwards [q.spread_card_pos,q.spread_snd.eventually hK,hmove,hstep]
    with p hp hk hm hf P N hP hn
  have hv := hm _ (hk hP (by omega))
  simp only [Vertical.target,map_add,map_smul,smul_eq_mul] at hv
  exact Evolution.transfer_error hp (fun r hr => hf r hr hP hn) hv

end

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {q : Cycle}
  {Δ c t ε m n : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack} {i j : ℕ}

theorem transfer (hs : Fits Q A S) (h : Selected ν X z μ Δ q)
    (hc : Room A S c) (hd : Vertical.Dyadic c)
    (e : Bool) (hi : Lowers q ν z Δ c i m) (hj : Lowers q ν z Δ c j n)
    (ht : Q.M * |t| ≤ 1/16) (ht' : Q.M * |t| + S.total Q.M ≤ Q.T) (d : ℕ)
    (hε : 0 < ε) :
    ∀ᶠ p in q.spread, ∀ {P N : Legs}, Fresh A e c p.2.2 P N →
      i+j+P.length+N.length ≤ d →
      |mean p.1 (fun r => read ν z (add S e Δ t r) e p.2 P N i j) -
        step ν z S e p.2 P N i j m n t| ≤ cost Q A d * t^2 + ε :=
  transfer_at hs.general h.general (ready_power q Q) hc hd e hi hj ht ht' d hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow
