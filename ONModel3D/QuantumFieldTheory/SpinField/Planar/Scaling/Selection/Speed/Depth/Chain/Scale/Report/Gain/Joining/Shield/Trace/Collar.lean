module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Edit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window

/-! A protected leg only compares cells within twice the room radius of its existing chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open scoped Classical

variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}

open Network.Flow.Room
open Acceleration.Start Acceleration.Start.Transfer
open Acceleration.Start.Contact (cell cell_inside leg)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {hv : X ⊆ V} {hw : X ⊆ W}

def Collar (u r : ℝ) (X V : Finset Site) : Prop :=
  ∀ x ∈ X, ∀ y, r * ‖x - y‖ < 2*u → y ∈ V

open Acceleration.Register (sorted sorted_increasing)
open Acceleration.Start.Contact (address holds exists_holds)

theorem cell_min (z : Item) {x : Site} (hx : x ∈ V)
    (he : ‖z.center - r • embed x‖ + F.protect*z.last F.ratio.val < u) :
    toLex (Contact.cell F u r V z) ≤ toLex x := by
  obtain ⟨i,hi⟩ := (sorted V _ rfl).surjective ⟨x,hx⟩
  have hi' : (sorted V _ rfl i).val = x := congrArg Subtype.val hi
  have hh : holds F u r V i.val z := Or.inr (by
    rw [address,dite_eq_left i.isLt,hi']
    exact he)
  have hn := exists_holds F u r V z
  have hle := Nat.find_min' hn hh
  have hl := hle.trans_lt i.isLt
  rw [Contact.cell,address,dite_eq_left hl,← hi']
  exact (sorted_increasing (X := V) rfl).monotone
    (show (⟨_,hl⟩ : Fin V.card) ≤ i from hle)

theorem cell_near (hp : 0 < F.protect) (hr : 0 < r) (h : X ⊆ V) (hc : Collar u r X W)
    (w : Fiber F u r X) (i : Fin w.val.1) : Contact.cell F u r V (w.val.2 i) ∈ W := by
  obtain ⟨x,hx,he⟩ := w.property.2.2 i
  have hl := (cell_inside (w.property.enlarge le_rfl h) i).2
  apply hc x hx
  let y := Contact.cell F u r V (w.val.2 i)
  change r * ‖x - y‖ < _
  rw [← Stress.Fixed.Construction.Mesh.Height.embed_norm,← Real.norm_of_nonneg hr.le,
    ← norm_smul,map_sub,smul_sub]
  have ht := dist_triangle (r • embed x) (w.val.2 i).center (r • embed y)
  simp only [dist_eq_norm] at ht
  refine ht.trans_lt ?_
  rw [norm_sub_rev (r • embed x)]
  have hb := mul_pos hp ((w.val.2 i).last_pos F.ratio_ge)
  dsimp only [y]
  linarith only [he,hl,hb]

theorem cell_same (hp : 0 < F.protect) (hr : 0 < r) (hv : X ⊆ V) (hw : X ⊆ W)
    (cv : Collar u r X V) (cw : Collar u r X W) (w : Fiber F u r X) (i : Fin w.val.1) :
    Contact.cell F u r V (w.val.2 i) = Contact.cell F u r W (w.val.2 i) :=
  toLex.injective (le_antisymm
    (cell_min _ (cell_near hp hr hw cv w i) (cell_inside (w.property.enlarge le_rfl hw) i).2)
    (cell_min _ (cell_near hp hr hv cw w i) (cell_inside (w.property.enlarge le_rfl hv) i).2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
