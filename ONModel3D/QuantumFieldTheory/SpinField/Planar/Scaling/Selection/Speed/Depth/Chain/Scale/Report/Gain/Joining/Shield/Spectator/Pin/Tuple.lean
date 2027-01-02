module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Tuple

/-! Identify the finite tensor of the untouched translated pin values with the ordinary ordered tuple before translation, including the empty case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open MeasureTheory Network Network.Flow Critical Finset
open QFTInfra.Foundation (Point Config)
open Reference (Reader)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter.Restart (wide)
open Scaling.Selection.Letter.Period.Magnetic.Placement (Layout shift)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid Invariant act)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window (encoded)
open Mark.Tree (nodes nodes_join nodes_scale mem_nodes)
open Slot (Mass Local shrinkBy)
open Placed (Avoid ApartFrom Span Far)
open Precision
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v s : ℝ} {ℓ n : ℕ}
    {V : Finset Site} {L : Layout F u v n} {z w : Flow.Family}
    {θ : Wide} {o : F.Tables}

open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Placement (stack translate translate_price)
open Acceleration.Support (Space Fiber Carrier slot toSlot unit tensor send measurable_send)
open Acceleration.Start (relocate measurable_relocate)
open Translation.Reversal
open Translation.Reversal.Monomial (Frozen frozen frozenPrice)
variable {r : ℝ}

abbrev Tuple (F : Frame κ) (v r : ℝ) (V : Finset Site) :=
  Fin V.card → Fiber F v r {0}

def locate (V : Finset Site) (i : Fin V.card) :
    Fiber F v r {0} → Fiber F v r {(V.equivFin.symm i).val} :=
  relocate (V.equivFin.symm i).val

theorem measurable_locate (i : Fin V.card) : Measurable (locate (F := F) (v := v) (r := r) V i) :=
  measurable_relocate _

theorem move_empty (i : Site) :
    relocate i (unit F v r {0}) = unit F v r {i} := by
  apply Subtype.ext
  exact congrArg (fun f : Fin 0 → Item => (⟨0,f⟩ : Flow.Family))
    (funext fun j => Fin.elim0 j)

def origin (Y : ↥V → Space F v r {0}) := N.tuple (Y ∘ V.equivFin.symm)

theorem frozen_tuple (Y : ↥V → Space F v r {0}) :
    frozen (fun i : ↥V => Acceleration.Start.move F v r i.val (Y i)) =
      N.reindex (send (locate V)) (measurable_send _ measurable_locate) (origin Y) := by
  let a := fun _ : Fin V.card => unit F v r {0}
  have ht := Acceleration.Support.tensor_send (α := fun _ => Fiber F v r {0})
    a (locate V) measurable_locate (Y ∘ V.equivFin.symm)
  have he : send (locate V) a = fun i => unit F v r {(V.equivFin.symm i).val} :=
    funext fun _ => move_empty _
  rw [he,Placed.tensor_tuple] at ht
  exact ht

def charge (θ : Wide) (y : Tuple F v r V) := ∏ i, Slot.price F θ.val (y i).val

theorem charge_pos (θ : Wide) (y : Tuple F v r V) : 0 < charge θ y :=
  prod_pos fun _ _ => Slot.price_pos ..

theorem frozen_charge (θ : Wide) (y : Tuple F v r V) :
    frozenPrice θ (send (locate V) y) = charge θ y :=
  prod_congr rfl fun i _ => translate_price (r • embed (V.equivFin.symm i).val) F θ.val (y i).val

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
