module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Presence

/-! Expose the support of each initial packet without changing the ambient reading. Imposing all switches is the mixed difference of the restricted sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch

open Finset Network Network.Flow Acceleration Calibration
open Support (Space)
open Precision.Circuit
open Precision.Circuit.Board (available)
open Precision.Circuit.Roster (Words)
open Translation.Packet (packets)
open Register (support)
open Parent (Length Entries)
open Cluster (Scheme)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {V B X : Finset Site} {m n : ℕ} {A : Type} [Fintype A]
    (g : Scheme F u r H δ m n) (l : Length F u r δ) (η : Wide)
    (hB : B ⊆ V) (old : Words A B → Space F (r*(1/2+δ)) r B)
    (d : Entries A F (r*(1/2+δ)) r)
    (W : A → Slot.Mass F u) (Q : Space F (r*(1/2+δ)) r V →L[ℝ] ℝ)
    (f : Words A V → ℝ)

set_option maxHeartbeats 1100000
local notation "D₀" => packets H (available H V B)
local notation "raw₁" => Board.part g l η hB old d W Q f

def allowed (U : Finset Site) :=
  ∑ P : ↥(D₀), if Acceleration.Register.support P.val ⊆ U then raw₁ P.property else 0

def required (X : Finset Site) :=
  ∑ P : ↥(D₀), if X ⊆ Acceleration.Register.support P.val then raw₁ P.property else 0

theorem all_allowed : allowed g l η hB old d W Q f V = Board.read g l η hB old d W Q f := by
  exact sum_congr rfl fun P _ => ite_eq_left (Board.active_inside P.property)

theorem difference_required (hx : X ⊆ V) :
    difference (allowed g l η hB old d W Q f) (V \ X) X =
      required g l η hB old d W Q f X := by
  refine difference_sum (disjoint_left.mpr fun _ hi hx => (mem_sdiff.mp hi).2 hx) (fun P : ↥(D₀) => Acceleration.Register.support P.val)
    (fun P => raw₁ P.property) fun P => ?_
  rw [sdiff_union_of_subset hx]
  exact Board.active_inside P.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch
end
