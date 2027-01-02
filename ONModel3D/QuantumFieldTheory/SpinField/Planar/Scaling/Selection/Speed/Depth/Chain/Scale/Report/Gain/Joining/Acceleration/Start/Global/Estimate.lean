module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.History

/-! Estimate the differentiated measures at every order, including orders below the finite mesh budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

variable {a b c : Wide} {l j r : ℕ} {K : Kernel I Z M m} {T : Reading I Z M m}

open Letter.Period.Magnetic.Initial (Tested)
namespace Bound
variable (h : Bound η θ h₀ B K)

open Precision.Shuffle (advance follows splitAt coefficient sign)
variable (x : ℕ → N (Surface.State I Z M m)) (t : ℝ)

def reverseCost (_h : Bound η θ h₀ B K) := Start.factor B (θ.val-η.val)

theorem reverseCost_one : 1 ≤ h.reverseCost := Start.factor_one h.one (sub_pos.mpr h.room)

theorem schedule (n : ℕ) : (h.operation n).Expense (max n h₀) h.reverseCost where
  one := h.reverseCost_one
  relax _ _ := pass_bound h.room _ _
  insert k hk i := by
    simp only [operation,dite_eq_left hk]
    exact (h.channel (le_max_right ..) hk i).bound

theorem history_jet (n l k j : ℕ) :
    h.history x n l k j =
      (h.operation n).jet (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => ℝ)
        (x l)) k j 0 := by
  induction k generalizing j with
  | zero =>
    simp only [history,Operation.jet]
    split <;> rfl
  | succ k ih =>
    change Precision.Shuffle.advance (h.operation n) k (h.history x n l k) j = _
    simp only [Precision.Shuffle.advance,Precision.Shuffle.splitAt,Operation.jet_successor,ih]

theorem history_bound (hj : k+j ≤ n) (l : ℕ) :
    ‖h.history x n l k j‖ ≤ (4*h.reverseCost*(max n h₀:ℕ))^k * ‖x l‖ * (2*h.reverseCost)^j := by
  let P : ℝ [×0]→L[ℝ] N W := ContinuousMultilinearMap.constOfIsEmpty ℝ _ (x l)
  rw [h.history_jet]
  have hc := Operation.jet_bound (h.schedule n) P (hj.trans (le_max_left ..))
  have hv := ((h.operation n).jet P k j).le_opNorm 0
  rw [Fintype.prod_empty,mul_one] at hv
  simpa only [P,ContinuousMultilinearMap.norm_constOfIsEmpty] using hv.trans hc

theorem terminal_bound (n k : ℕ) (μ : N W) : ‖h.terminal n k μ‖ ≤ ‖μ‖ :=
  (ContinuousLinearMap.le_opNorm (lower η (h.level n k)) μ).trans
    (mul_le_of_le_one_left (norm_nonneg _) (lower_bound ..))

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
