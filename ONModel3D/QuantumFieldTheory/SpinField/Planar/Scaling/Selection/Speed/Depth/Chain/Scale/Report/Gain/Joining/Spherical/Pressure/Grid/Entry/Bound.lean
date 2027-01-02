module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Regular

/-! Both averages preserve the pointwise estimate. The bound uses the
number of visited cells, unchanged by reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry

open Finset Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Grid.Orbit (mirror mirror_twice)
open Pressure.Convolution (Carried lift reversal reversal_lift)
open Reflected (reflect)
open Polarity (neg)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u s r δ B : ℝ}
    {n b k : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {i : Finset (Cell n)}
    (T : U →L[ℝ] U) (f : Finset (Cell n) → (Cell n → U) → N Graph)

set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 150000

local notation "turn" => Orientation.low n U
local notation "σ" => Projection.bundle (fun _ : Cell n => T)
local notation "X" => (Cell n → U)
local notation "θ" => (1/(n:ℝ))

open Grid.Orbit (mirror_card mirror_live)
open Pressure.Geometry (active)

theorem spin_bound (h : ∀ y, ‖T y‖ = ‖y‖) (x : X) : ‖(σ) x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (h (x i)).trans_le (norm_le_pi_norm x _)

theorem norm (h : ∀ y, ‖T y‖ = ‖y‖) (b₀ : ℕ → ℝ)
    (hf : ∀ j ∈ active n A ha, ∀ y, ‖y‖ ≤ B → ‖f j y‖ ≤ b₀ j.card)
    (hi : i ∈ active n A ha) {x : X} (hx : ‖x‖ ≤ B) :
    ‖average T f i x‖ ≤ b₀ i.card := by
  have hh (j : Finset (Cell n)) (hj : j ∈ active n A ha) (y : X) (hy : ‖y‖ ≤ B) :
      ‖inside T f j y‖ ≤ b₀ j.card :=
    Balance.half_bound (hf j hj y hy) ((Coupling.neg_cost _).trans_le
      (hf j hj _ ((spin_bound T h y).trans hy)))
  refine Balance.half_bound (hh i hi x hx) ((Reflected.norm _).trans_le ?_)
  exact (hh _ (mirror_live hi) _ (((turn).norm_map x).le.trans hx)).trans_eq
    (congrArg b₀ (mirror_card i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry
end
