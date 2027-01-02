module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Trade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tensor

/-! Check the two physical actions first on the charged atoms. Normal test tables determine the same actions on arbitrary registered measures. -/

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

theorem tested_atom {f g : N W → ℝ} (hf : Tested f) (hg : Tested g)
    (he : ∀ w, f (atom a w) = g (atom a w)) : f = g := by
  refine hf.ext hg fun w => ?_
  obtain ⟨T,hT⟩ := hf
  obtain ⟨S,hS⟩ := hg
  have ha := he w
  simp only [atom,hT,hS,map_smul,_root_.smul_apply,smul_eq_mul] at ha
  rw [hT,hS]
  exact mul_left_cancel₀ (Surface.charge_pos a w).ne' ha

def level (n k : ℕ) := Start.width h.room (max n h₀) k

theorem level_le (hl : l ≤ n) (hk : k ≤ l) : (h.level l k).val ≤ (h.level n k).val :=
  Precision.Seed.Bare.wide h.room (max_le_max hl le_rfl) (hk.trans (le_max_left ..))

theorem relaxed (hk : k < n) : (h.level n (k+1)).val ≤ (h.level n k).val :=
  (width_step h.room (hk.trans_le (le_max_left n h₀))).trans_le (sub_le_self _
    (div_nonneg (sub_nonneg.mpr h.room.le) (Nat.cast_nonneg _)))

theorem relax_atom (hk : k < n) (w : W) :
    (h.operation n).relax k (atom (h.level n k) w) = atom (h.level n (k+1)) w :=
  lower_atom (h.relaxed hk) w

theorem insert_atom (hk : k < n) (i : ℕ) (w : W) :
    (h.operation n).insert k i (atom (h.level n k) w) =
      Surface.charge (h.level n (k+1)) w • K (h.level n (k+1)) i w := by
  have hk' := hk.trans_le (le_max_left n h₀)
  simp only [operation,dite_eq_left hk',atom,map_smul,Channel.push_dirac]
  change Surface.charge (Start.width h.room (max n h₀) k) w •
    (loss h.room (max n h₀) k w • K (h.level n (k+1)) i w) = _
  rw [smul_smul,loss_price h.room hk']
  rfl

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
