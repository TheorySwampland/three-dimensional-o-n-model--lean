module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired

/-! The two rates from the same returning sample feed one finite
ensemble. Both signs then pass through the same remote average. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed

open Collision Filter
open FirstZero.Orbit (stage Cycle unitReading)
open Cloud (Stage)
open Collision.Ring (Stack)
open Collision.Evolution (Ensemble)
open Projection (Proper left right band Close actualAt mainAt unitAt unit_pos_at coefficient_pos)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {S : Stack}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {q : Cycle} {k : ℕ} {s R δ ε T : ℝ}
    {W : Peak.Windows}

theorem pass_at (h : SelectedAt ν X₀ z μ Γ q) (hQ : Flow.Ready q Q)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (hs : Proper k s)
    {γ β : ℝ} (hx : Flow.RatesAt q ν z Γ (unitReading μ) false 0 (2*s^2) γ)
    (hy : Flow.RatesAt q ν z Γ (unitReading μ) true k (2*s^2) β)
    (hr : 10 ≤ R) (ht : 0 ≤ T) (hδ : 0 < δ)
    (hf : FitsAt Q (band W R hδ) S)
    (hT : Q.M * |T| + Q.M * |T| + S.total Q.M ≤ Q.T) (hε : 0 < ε) :
    ∃ D : Ensemble, Evolution.Average D ∧ (∀ S ∈ D.support, FitsAt Q (band W R hδ) S) ∧
      ∀ p, ∀ᶠ a in (stage q.main : Filter Stage),
        Close W a.2 δ ε (actualAt p D (ν a.2) z Γ k R s T a)
          (mainAt (ν a.2) z Γ (Coupled.useStack p S) k R (Projection.X s T) (Projection.Y s T p) a) := by
  have hsc := hs.scale_pos T
  have hun := unit_pos_at Γ (by linarith only [hr] : 0 < R) k
  have hco := coefficient_pos k
  let d := 6+2*(k+2)
  obtain ⟨D,hD⟩ := Paired.joint_at hf h hQ hx hy d left (right s) T hT
    (by positivity : 0 < ε * unitAt Γ R k / (2 * Projection.scale s T * Projection.coefficient k))
  exact ⟨D,hD.prob,hD.fit,transfer_at h.toSampleAt hd hs hr ht hδ hε hD⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed
