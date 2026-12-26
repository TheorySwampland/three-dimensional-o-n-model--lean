module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Budget
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Iterate

/-! Choose each outer family before the families inside it. The outer
stack is fixed for each application of the reflected estimate, whereas
the quadratic error depends only on the original budget. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Collision.Ring (Stack)

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {b : ℕ → ℝ}
  {Δ t ε α γ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack} {e : Bool} {k : ℕ}

theorem evolve (hs : Fits Q A S) (h : Input ν X z μ Δ) (hu : UnitCovariance μ Δ)
    (hb : CollisionLaw μ Δ b) (hr : Rates ν z Δ b e k α γ)
    (d n : ℕ) (v : ℝ × ℝ) (hε : 0 < ε) (ht : Q.M * |t| ≤ 1/16)
    (hT : (n : ℝ) * (Q.M * |t|) + S.total Q.M ≤ Q.T) :
    ∃ D : Ensemble, Result Q A S D e k d v ((advance e α t)^[n] v)
      (error n t v (cost Q A (k+k+2+d) * t^2 + ε)) (n * (Q.M * |t|)) := by
  obtain ⟨D,hD⟩ := Coupled.evolve hs h hu hb hr d n v hε ht hT
  exact ⟨D,hD.prob,hD.fit,hD.spent,hD.bound false⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
