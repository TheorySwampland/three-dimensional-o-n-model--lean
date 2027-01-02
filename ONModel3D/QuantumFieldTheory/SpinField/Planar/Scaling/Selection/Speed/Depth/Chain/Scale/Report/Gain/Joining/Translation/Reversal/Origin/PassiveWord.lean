module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Passive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.PiecesOf

/-! The actual prescribed word supplies the exterior letters in the same order as the complement of the visited set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit
open Precision.Circuit.Action (Atom Port Uses Input Rendered Sample)
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Layout)
open Slot (scale)
open Precision.Circuit.Exterior (act_one)

variable {H δ : ℝ} {m n ℓ : ℕ} {B : Finset Site}
    (g : Cluster.Scheme F u (scale F ℓ).val H δ m n)
    (l : Parent.Length F u (scale F ℓ).val δ)
    (hs : (scale F ℓ).val/2 < 1/2)

local notation "r₀" => Subtype.val (scale F ℓ)
local notation "v₀" => Subtype.val (scale F ℓ) * (1/2+δ)
set_option maxHeartbeats 1100000

variable {θ : Wide} {K : ℝ} {T : Finset Site} {A E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ∀ X, Bare F v (scale F ℓ).val X η θ K)
    (S : Start.Source F v (scale F ℓ).val θ E)
    (J : Site → A → E →L[ℝ] Space F ((scale F ℓ).val/2) (scale F ℓ).val {0})
    (U : A → Slot.Mass F u) (x : ↥T → A)

open Shield.Frontier.Letter.Activation.Record
open Scaling.Selection.Letter.Period.Magnetic.Recovery (reprice)
open Passive (Compatible)

variable (W : Site → A → Space F ((scale F ℓ).val/2) (scale F ℓ).val {0})
    (t : ℝ) (e : E)

theorem word_cut (h : RoomFor (r₀) v ((r₀)*u) v X (T \ X) T)
    (hc : Compatible h (D X) (D T)) (hn : ∀ Z, (D Z).Natural)
    (ht : t ≠ 0)
    (hs : ∀ (Z : Finset Site) (c : ↥Z → A),
      Summable fun n => ‖t^n • localRows D S e J W (placed g θ U) t Z c n‖) :
    Direct.Stack.Same η (Passive.project X ((Shield.Frontier.Letter.Activation.Record.marked (D T)).gathered
      (labelledSource S e J W (placed g θ U) t x) t))
      (h.glue η (piecesOf D S e J W (placed g θ U) t x X h.fst)
        (Precision.Raise.idle g η l.small l.lattice
          (reprice (le_refl u) (D T).room.le ∘ U) (T \ X) (outsideWord h.snd x))) := by
  have hh := passive_product D S e J W (placed g θ U) t hc hn ht (subword h.fst x)
    (Precision.Raise.idle g θ l.small l.lattice U (T \ X) (outsideWord h.snd x)) x
    (labelled_cut g l S J U x h W t e) hs
  rw [lower_idle g l] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
