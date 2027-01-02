module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Menu

/-! The base width determines the velocity at every intermediate width.
Keep the occupied cell sum outside the coefficient convolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a θ : Wide} {B α : ℝ}

variable {r A : ℝ} {L : Cell n → Kernel (Cell n) Unit M n} (h : Program a θ B L r A)

include h


local notation "W" => Surface.State (Cell n) Unit M n

theorem Program.paid {T : Reading (Cell n) Unit M n} (hs : Scaled a θ T)
    {b : Wide} (ha : a.val ≤ b.val) (hb : b.val ≤ θ.val) (w : W) (i j : ℕ) :
    Surface.charge b w * N.eval _ (menu L b i w) (T b j) =
      N.eval _ (Surface.charge a w • menu L a i w) (T a j) := by
  rw [← h.natural a b le_rfl ha hb i w,lower_read hs le_rfl ha hb,
    map_smul,_root_.smul_apply,smul_eq_mul]

theorem Program.of_row {T : Reading (Cell n) Unit M n} (hs : Scaled a θ T)
    (hv : ∀ (j : ℕ) (w : W),
      ∑ p, ∑ i ∈ range (j+1), N.eval _ (Surface.charge a w • L p a i w) (T a (j-i)) =
        Surface.charge a w * (((j+1:ℕ):ℝ) * T a (j+1) w)) :
    Velocity a θ (menu L) T := by
  intro b ha hb j w
  apply mul_left_cancel₀ (Surface.charge_pos b w).ne'
  rw [mul_sum]
  calc
    _ = ∑ i ∈ range (j+1), N.eval _ (Surface.charge a w • menu L a i w) (T a (j-i)) :=
      sum_congr rfl fun i _ => h.paid hs ha hb w i (j-i)
    _ = ∑ p, ∑ i ∈ range (j+1), N.eval _ (Surface.charge a w • L p a i w) (T a (j-i)) := by
      simp only [menu,Finset.smul_sum,map_sum,_root_.sum_apply]
      rw [sum_comm]
    _ = _ := by
      rw [hv j w,mul_left_comm,hs a b le_rfl ha hb (j+1) w,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
