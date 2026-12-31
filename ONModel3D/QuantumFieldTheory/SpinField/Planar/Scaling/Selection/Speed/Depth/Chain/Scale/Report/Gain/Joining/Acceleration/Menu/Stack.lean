module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Encode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Probe

/-! Stack one ordinary magnetic point in each selected child.
Their juxtaposition is a plain family, so its polynomial is
just the product of the individual magnetic variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

open Letter.Period.Magnetic.Placement (stack)
open Letter.Period.Magnetic.Initial.Window (stack_plain)
open Finset

theorem legs (Δ : ℝ) (w : Fin n → Flow.Family) :
    allLegs (fieldAt Δ) (stack w) = ∏ i, allLegs (fieldAt Δ) (w i) := by
  induction n with
  | zero =>
    rw [prod_of_isEmpty]
    exact prod_of_isEmpty (ι := Fin 0) _
  | succ n ih =>
    rw [stack,allLegs_join,Fin.prod_univ_succ,ih]

variable {p : Flow.Pattern} (b : Fits F u r m j n p) (h : Room F u η γ) (c : Placement F u)

def assembled := b.layout.assemble (fun i => h.centerLeg c (p.color i))

theorem ordinary : Plain (assembled b h c).val := by
  apply stack_plain
  exact fun _ _ => rfl

theorem polynomial (Δ : ℝ) :
    allLegs (fieldAt Δ) (assembled b h c).val =
      ∏ i, (((scale F n).val * F.ends.unit.val)^Δ) •
        (MvPolynomial.X (p.color i,location r (scale F j).val m (p.point i)) : Mobius.Table) := by
  rw [assembled,Letter.Period.Magnetic.Placement.Layout.assemble,legs]
  refine prod_congr rfl fun i _ => ?_
  unfold allLegs
  let _ : Unique (Fin (b.layout.families (fun i => h.centerLeg c (p.color i)) i).1) :=
    inferInstanceAs (Unique (Fin 1))
  rw [Fintype.prod_unique]
  change (if (0:ℕ) = 0 then fieldAt Δ
    ((scale F n).val • (0:Point 2) + location r (scale F j).val m (p.point i),
      scale F n * F.ends.unit,p.color i) else 1) = _
  rw [ite_eq_left rfl,smul_zero,zero_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
