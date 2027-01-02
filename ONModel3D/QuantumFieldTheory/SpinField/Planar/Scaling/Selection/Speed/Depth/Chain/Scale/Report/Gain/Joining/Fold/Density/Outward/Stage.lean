module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Internal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Price
import Mathlib.Tactic.Ring

/-! Obtain all intermediate magnetic rings on the enlarged box at the same measured layer. The radius is expressed in the original depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward

open Critical Filter Finset Real Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}
    {β : Group3 →* Equiv.Perm A} {m C : ℕ} {K : Channel (width m) A}
    {ν : State} {ε α : ℝ} {l : Filter ℕ} {T : ℕ → ℕ}

set_option maxHeartbeats 1800000

def Available (w : Expense.Price ν m ε) (hc : Meet.Mixing.Interior K)
    (β : Group3 →* Equiv.Perm A) (U : ℤ → Expansion ℕ A X)
    (s j n k : ℕ) (α D : ℝ) : Prop :=
  ∀ hb : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
    ∀ L ≥ 1, ∀ P : Sensor A 0 L, Carrier.Spin.Covariant β (Carrier.reader P) →
      TreeJet.Measured (S := box (Survey.extentBox m n)) P ν
        (TreeJet.table (U := U) hb (box (Survey.extentBox m n)) x) →
      Expense.Stage w hc β n k L (Arm.test α k j) (exp (-(D+10)*n))
        (TreeJet.table (U := U) hb (box (Survey.extentBox m n)) x)

theorem stage (hC : 1 ≤ C) (w : Expense.Price ν m ε) (hp : Production l T K U)
    (hc : Meet.Mixing.Interior K) (hr : Respects β K) (hi : Expense.Internal l T β U)
    (k : ℕ) (ha : 0 < α) (D : ℝ) :
    ∀ᶠ a in late l T, Available w hc β U a.1 a.2 (C*a.2) k α D := by
  let B := TreeJet.Layout.budget m 1
  filter_upwards [Lag.Endcap.Domain.transferable hp hC B k ha w.tolerance w.small ((D+10)*C),
    internal hi C B k,late_high.eventually_ge_atTop 1] with a ht hi hj hb x hx L hL P hP hQ
  refine ⟨hL,(exp_pos _).le,⟨P,hP,hQ⟩,hr,?_,?_⟩
  · exact hi hb x hx _ (TreeJet.Layout.window_le m 1 (Nat.mul_pos hC hj))
  have h : -(D+10)*((C*a.2:ℕ):ℝ) = -((D+10)*C)*a.2 := by
    rw [Nat.cast_mul,neg_mul,neg_mul,mul_assoc]
  rw [h]
  intro I J _ _ t H u hv P₀ V hv₀
  exact ht hb x hx (box (Survey.extentBox m (C*a.2))) hv₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward
end
