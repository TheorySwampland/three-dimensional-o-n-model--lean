module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Choices

/-! Evaluate every component with its own independently chosen marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Finset Acceleration
open scoped Classical Topology
open Network Network.Flow
open Acceleration.Support (Space)
open Acceleration.Bundle (Pair)
open Acceleration.Register (Packet size anchor constant)
open Acceleration.Cluster (Scheme Paid entry site overhead overhead_one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {s d : ℕ} {q C L ε : ℝ}
    {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

variable {S : Finset (Finset Site)}

variable (hp : Paid F η a m H ε q)

theorem degree_choices (hS : Covers m H Y S) (x : Pair F u r) (d : ℕ) :
    (expansion g η hp).terms Y d (fun _ => ((0:ℝ),x)) =
      ∑ i : ↥(choices m H S Y), if d = i.val.1.card then selected g η q x i else 0 := by
  change coefficient g η q Y d _ = _
  rw [coefficient_choices g η q hS,_root_.sum_apply,← sum_attach]
  exact sum_congr rfl fun i _ => contribution_eval g η q x i d

theorem finite_sum (hS : Covers m H Y S) (x : Pair F u r) :
    ((expansion g η hp).terms Y).sum ((0:ℝ),x) =
      ∑ i : ↥(choices m H S Y), selected g η q x i := by
  simp only [FormalMultilinearSeries.sum,degree_choices g η hp hS]
  apply HasSum.tsum_eq
  exact hasSum_sum fun i _ => hasSum_ite_eq i.val.1.card (selected g η q x i)

theorem evaluation (hS : Covers m H Y S) (hY : Y.Nonempty) (x : Pair F u r)
    (hx : ‖((0:ℝ),x)‖ₑ < (expansion g η hp).series.terms.radius) :
    Bundle.view F u r (q^2) Y ((expansion g η hp).series.run 0 x) =
      ∑ i : ↥(choices m H S Y), selected g η q x i :=
  ((expansion g η hp).evaluation hY _ _ hx).trans (finite_sum g η hp hS x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
