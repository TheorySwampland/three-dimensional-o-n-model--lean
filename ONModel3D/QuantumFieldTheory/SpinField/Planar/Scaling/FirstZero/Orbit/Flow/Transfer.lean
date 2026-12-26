module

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
open Collision.Evolution (Budget Band Fits Room Fresh add read test step cost)
open Collision.Lower (mean)
open Layers (Lowers)
open Collision.Ring (Stack)
open Replica.Free (Legs)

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
        step ν z S e p.2 P N i j m n t| ≤ cost Q A d * t^2 + ε := by
  obtain ⟨K,hK⟩ := allowed q.main hs hc e d
  have he : ∀ᶠ p in q.phase, ∀ {P N : Legs}, Fresh A e c p.2.2 P N →
      i+j+P.length+N.length ≤ d →
      |read ν z (add S e Δ t p.1) e p.2 P N i j -
        (read ν z S e p.2 P N i j +
          t * test ν z S p.2.2 P N (Vertical.marked e Δ p.1 p.2 i j))| ≤
            cost Q A d * t^2 := by
    rw [Cycle.phase,eventually_curry_iff]
    filter_upwards [q.radial_pos,q.radial_zero.eventually_le_const hc.pos,fits_add q hs e ht ht']
      with r hr hrc hp
    exact single_step q.main hs hc hr hrc hp i j d
  have hmove := Lift.move h hc.pos hd e hi hj K
    (by positivity : 0 < ε / (|t|+1))
  have hstep := q.spread_all (P := fun r a => ∀ {P N : Legs}, Fresh A e c a.2 P N →
    i+j+P.length+N.length ≤ d →
    |read ν z (add S e Δ t r) e a P N i j -
      (read ν z S e a P N i j + t * test ν z S a.2 P N (Vertical.marked e Δ r a i j))| ≤
        cost Q A d * t^2) he
  filter_upwards [q.spread_card_pos,q.spread_snd.eventually hK,hmove,hstep]
    with p hp hk hm hf P N hP hn
  have hv := hm _ (hk hP (by omega))
  simp only [Vertical.target,map_add,map_smul,smul_eq_mul] at hv
  exact Evolution.transfer_error hp (fun r hr => hf r hr hP hn) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow
