module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Domain.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.District
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The original thin sensors, the raw points and the inflated terminal sensors all fit in pairwise disjoint half-diameter balls. Translating the list does not change this separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Domain

open Critical Network Filter Reference Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Allowed Ready)
open Survey (Index shell thickness extentBox)
open TreeJet.Layout (Placed Fits point diameter smallBox)
open Contact (marks Words)
open Reconcile.Transport (Position)
open scoped Classical Topology

variable {κ A : Type} [Fintype A] {F : Flow.Frame κ} {b : Book κ}
    {m g j J j' : ℕ} {K : Channel (width m) A} {ρ : Spacing}
    {ε : ℝ} {t : F.Tone} {u : Words t} {v : List Signal.Mark} {y : Site}
local notation "β" => (width m : ℝ)

variable {p : Signal.Mark} {a : List Signal.Mark}

def region (ρ : Spacing) (p : Signal.Mark) : Set Site :=
  {x | ‖x-p.1‖ ≤ (diameter ρ p:ℝ)/2}

theorem center (ρ : Spacing) (p : Signal.Mark) : p.1 ∈ region ρ p := by
  change ‖p.1-p.1‖ ≤ _
  rw [sub_self,norm_zero]
  positivity

theorem separate (h : Position K g j' ρ a (v.map (Reconcile.Shift.move y))) :
    Pairwise fun i l : Index v => Disjoint (region ρ (v.get i)) (region ρ (v.get l)) := by
  intro i l hil
  have ht := h.gap (index v y i) (index v y l) ((index v y).injective.ne hil)
  rw [get,get] at ht
  change ((diameter ρ (v.get i):ℝ)+diameter ρ (v.get l))/2 <
    ‖(y+(v.get i).1)-(y+(v.get l).1)‖ at ht
  rw [add_sub_add_left_eq_sub] at ht
  refine Set.disjoint_left.mpr fun x hi hl => ?_
  have hx := norm_sub_le_norm_sub_add_norm_sub (v.get i).1 x (v.get l).1
  rw [norm_sub_rev _ x] at hx
  change ‖x-(v.get i).1‖ ≤ (diameter ρ (v.get i):ℝ)/2 at hi
  change ‖x-(v.get l).1‖ ≤ (diameter ρ (v.get l):ℝ)/2 at hl
  linarith only [hx,hi,hl,ht]

theorem lower (h : Position K g j' ρ a (v.map (Reconcile.Shift.move y))) (i : Index v) :
    64 ≤ ρ.val * (v.get i).2.1 := by
  have ht := TreeJet.Layout.diameter_pos (h.site (index v y i)).room
  rw [get] at ht
  exact ht

theorem inside (hρ : 128 ≤ (g:ℝ)*ρ.val) (hd : 64 ≤ ρ.val*p.2.1)
    (hx : (g:ℝ)*‖y-p.1‖ ≤ 2*p.2.1) : y ∈ region ρ p := by
  have ht := mul_le_mul_of_nonneg_left hx ρ.property.le
  have he := mul_le_mul_of_nonneg_right hρ (norm_nonneg (y-p.1))
  have hh : ρ.val*p.2.1 < (diameter ρ p:ℝ)+1 := Nat.lt_floor_add_one _
  change ‖y-p.1‖ ≤ _
  linarith only [ht,he,hh,hd]

theorem sensor (h : Expense.Record K g J v) (hj : j ≤ J)
    (hp : Position K g j' ρ a (v.map (Reconcile.Shift.move y)))
    (hρ : 128 ≤ (g:ℝ)*ρ.val) (i : Index v) :
    (↑(TreeJet.Entry.support K (TreeJet.Entry.thin m g j (v.get i))) : Set Site) ⊆
      region ρ (v.get i) :=
  fun _ hx => inside hρ (lower hp i)
    (Survey.input_distance h.interior h.positive
      (pow_pos (zero_lt_one.trans_le (le_max_left 1 j)) 4) (diameter_le h hj i) hx h.base)

theorem district (h : Expense.Record K g J v) (hj : j ≤ J)
    (hp : Position K g j' ρ a (v.map (Reconcile.Shift.move y)))
    (hρ : 128 ≤ (g:ℝ)*ρ.val) (i : Index v) :
    (↑(Survey.district m g (thickness 4 j) (v.get i) (thickness 4 j)) : Set Site) ⊆
      region ρ (v.get i) :=
  fun _ hx => inside hρ (lower hp i) (Survey.district_distance h.base h.positive
    (pow_pos (zero_lt_one.trans_le (le_max_left 1 j)) 4) (diameter_le h hj i) hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Domain
end
