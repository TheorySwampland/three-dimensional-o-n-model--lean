module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Sorted

/-! Register a point at the first cell containing its full protected ball. The ordering of the cells is preserved under translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

open Register (sorted)

def address (X : Finset Site) (i : ℕ) : Site :=
  if h : i < X.card then (sorted X _ rfl ⟨i,h⟩).val else 0

def holds (F : Frame κ) (u r : ℝ) (X : Finset Site) (i : ℕ) (z : Item) : Prop :=
  X.card ≤ i ∨ ‖z.center - r • embed (address X i)‖ + F.protect*z.last F.ratio.val < u

theorem exists_holds (F : Frame κ) (u r : ℝ) (X : Finset Site) (z : Item) :
    ∃ i, holds F u r X i z := ⟨X.card,Or.inl le_rfl⟩

def cell (F : Frame κ) (u r : ℝ) (X : Finset Site) (z : Item) : Site :=
  address X (Nat.find (exists_holds F u r X z))

theorem measurable_cell (F : Frame κ) (u r : ℝ) (X : Finset Site) :
    Measurable (cell F u r X) := by
  refine (measurable_from_nat (f := address X)).comp
    (measurable_find (exists_holds F u r X) ?_)
  intro i
  exact (MeasurableSet.const _).union (measurableSet_lt
    (((Item.measurable_center.sub measurable_const).norm).add
      ((Item.measurable_last _).const_mul _)) measurable_const)

theorem cell_inside (hw : Carrier F u r X w) (a : Fin w.1) :
    cell F u r X (w.2 a) ∈ X ∧
      ‖(w.2 a).center - r • embed (cell F u r X (w.2 a))‖ +
        F.protect * (w.2 a).last F.ratio.val < u := by
  obtain ⟨x,hx,he⟩ := hw.2.2 a
  obtain ⟨i,hi⟩ := (sorted X _ rfl).surjective ⟨x,hx⟩
  have ht : address X i.val = x := by
    rw [address,dite_eq_left i.isLt]
    exact congrArg Subtype.val hi
  have hu : holds F u r X i.val (w.2 a) := Or.inr (by rw [ht]; exact he)
  have hn := exists_holds F u r X (w.2 a)
  have hl := lt_of_le_of_lt (Nat.find_min' hn hu) i.isLt
  refine ⟨?_,(Nat.find_spec hn).resolve_left hl.not_ge⟩
  rw [cell,address,dite_eq_left hl]
  exact (sorted X _ rfl _).property

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
