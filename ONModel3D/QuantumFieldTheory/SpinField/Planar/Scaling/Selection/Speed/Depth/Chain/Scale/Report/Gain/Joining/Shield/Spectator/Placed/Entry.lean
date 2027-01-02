module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Display

/-! Express both the displayed local table and the actual placed law on one unscaled tuple. Their denominators agree before taking a normal average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Critical Network Network.Flow MeasureTheory Finset
open Acceleration.Support (Fiber Carrier slot measurable_slot Space toSlot tuple_post)
open Scaling.Selection.Letter.Period.Magnetic.Placement (Layout stack)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Network.Flow.Slot (Mass Local price price_pos)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Precision
open Precision.Chart.Child (display)
open scoped Classical

variable {κ : Type} {F : Frame κ} {V : Finset Site} {ℓ : ℕ} {u r v : ℝ}
    {O : Set (Point 2)} {A : Type}

def charge (θ : Wide) (w : Input F r V) :=
  ∏ i, Slot.price F θ.val (w i).val

theorem charge_pos (θ : Wide) (w : Input F r V) : 0 < charge θ w :=
  Finset.prod_pos fun _ _ => price_pos _ _ _

def inputs (Y : ↥V → Space F (r/2) r {0}) : N (Input F r V) :=
  N.tuple (Y ∘ V.equivFin.symm)

theorem display_entry (ℓ : ℕ) (θ : Wide) (hA : 1 ≤ F.protect) (hs : (Slot.scale F ℓ).val/2 < 1/2)
    (L : Layout F ((Slot.scale F ℓ).val/2) v V.card) (R : Mass F v →L[ℝ] ℝ) (ht : Tested R)
    (Y : ↥V → Space F ((Slot.scale F ℓ).val/2) (Slot.scale F ℓ).val {0}) :
    ∃ f : Table.Map (Input F (Slot.scale F ℓ).val V), display ℓ θ hA hs L R Y = N.eval _ (inputs Y) f ∧
      ∀ w, charge θ w * f w = R (Slot.point θ (L.assemble (Acceleration.Support.slot ∘ w))) := by
  obtain ⟨t,ht⟩ := ht
  change ∃ f : Table.Map (Input F (Slot.scale F ℓ).val V),
    R (L.move θ hA hs (N.tuple (fun i => N.reindex Acceleration.Support.slot measurable_slot
      (Y (V.equivFin.symm i))))) = _ ∧ _
  rw [ht,Layout.move,N.eval_push,tuple_post Acceleration.Support.slot measurable_slot (fun i => Y (V.equivFin.symm i)),
    N.eval_reindex]
  refine ⟨_,rfl,fun w => ?_⟩
  rw [N.pre_apply,N.pull_apply,ht,Slot.point,map_smul,_root_.smul_apply,
    N.eval_dirac,← mul_assoc]
  refine congrArg (· * _) ?_
  exact mul_div_cancel₀ _ (charge_pos θ w).ne'

theorem placed_entry {θ : Wide} (b : Zoom.Columns A F u r θ) (x : ↥V → A)
    (g : Table.Map (Fiber F u r V)) :
    let L := Acceleration.Start.layout F b.pos b.lower V.equivFin.symm
    ∃ f : Table.Map (Input F r V),
      N.eval _ (b.placed V x) g = N.eval _ (inputs (b.column ∘ x)) f ∧
      ∀ w, charge θ w * f w = Slot.price F θ.val (family F b.pos V w) * g (L.assemble w) := by
  intro L
  let a := fun _ : Fin V.card => Acceleration.Support.unit F (r/2) r {0}
  change ∃ f : Table.Map (Input F r V), N.eval _
    (L.move θ b.protect b.small (Acceleration.Support.tensor (α := fun _ => Fiber F (r/2) r {0})
      a (b.column ∘ x ∘ V.equivFin.symm))) g = _ ∧ _
  rw [tensor_tuple,Acceleration.Support.Layout.move,N.eval_push]
  refine ⟨_,rfl,fun w => ?_⟩
  rw [N.pull_apply,← mul_assoc]
  exact congrArg (· * g (L.assemble w)) (mul_div_cancel₀ _ (charge_pos θ w).ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
