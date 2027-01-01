module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Transfer

/-! Both the single bottom letter and a preceding inner ring have sparse joint records with the observing shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Critical hiding halfTurn
open Finset Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center region)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Survey (thickness extentBox)
open Layout (smallBox budget depth cell reach inner outer hub)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m j d L b t r g : ℕ}
    {K : Channel (width m) A} {p x : Site}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "R" => Layout.report m j d p
local notation "c" => Entry.cost 1 j

def pointKernel (A : Type) [Fintype A] {U : Finset Site} (i : ↥U) :
    Kernel (↥U → A) A where
  prob w a := if w i = a then 1 else 0
  nonneg _ _ := by split <;> simp
  total _ := by simp

theorem point_uses {U : Finset Site} (A : Type) [Fintype A] (i : ↥U) :
    (pointKernel A i).Uses {i.val} := by
  intro w z h
  simp only [pointKernel,h i (Set.mem_singleton _)]

theorem point_report {U : Finset Site} (i : ↥U)
    (f : A → WordJet.Direction) (w : ↥U → A) :
    report (pointKernel A i) f w = f (w i) := by
  simp [report,pointKernel,apply_ite PowerSeries.C]

theorem point_sensed {U : Finset Site} {P : Kernel (↥U → A) I}
    (h : Survey.Sensed K t j P.prob) (i : ↥U) (ht : t + 1 ≤ b) :
    Survey.Sensed K b j (P.join (pointKernel A i)).prob := by
  let V : Finset Site := {i.val}
  have hi : V ⊆ U := singleton_subset_iff.mpr i.property
  let a : ↥V := ⟨i.val,mem_singleton_self _⟩
  exact h.attach hi (pointKernel A a).privateLaw (by simpa [V] using ht)

variable [Nonempty A]

namespace Position

variable (h : Position m j d p) (hc : Meet.Mixing.Interior K)
    {P : Kernel (↥(box (extentBox m j)) → A) I} {V : Kernel (↥(box (extentBox m j)) → A) J}
local notation "Near" => (Layout.inner m j d p : Set Site)
local notation "Ext" => (Layout.outer m j d p : Set Site)ᶜ

include h hc

set_option maxHeartbeats 1200000
theorem opening (hp : P.Uses Near) (hv : V.Uses Ext)
    (hz : Survey.Sensed K (j^B) j («S» := box (extentBox m j)) (I := Entry.Output A R × I)
      (Kernel.join (Entry.sample K R (h.within hc)) P).prob) :
    Opening (I := I) (J := J) («S» := box (extentBox m j)) K B j (Layout.depth m j d)
      (Layout.reach m j d) (Layout.origin m j d p) (h.within hc) P V := by
  have hb : j ≤ B*j := Nat.le_mul_of_pos_left _ (by unfold budget; omega)
  refine ⟨Layout.window_le m 1 h.positive,h.degree.1,h.depth_le.trans hb,h.size,h.origin,
    ⟨P.privateLaw,V.privateLaw,?_,?_⟩,⟨j,hb,?_⟩,⟨j,hb,hz⟩⟩
  · intro w z he
    exact hp _ _ fun i hi => he i (mem_box_norm.mpr ((Block.mem_move_box _ _ _).mp hi))
  · intro w z he
    exact hv _ _ fun i hi => he i fun hi' => hi
      ((Block.mem_move_box _ _ _).mpr (mem_box_norm.mp hi'))
  exact (h.annular hc).bundle.sensed.widen (Entry.cost_le (N := 1) le_rfl h.large)

omit [Nonempty A] hc in
theorem spare : c + c ≤ j^B :=
  (Nat.add_le_add (Nat.le_mul_of_pos_left _ h.positive)
    (Nat.le_mul_of_pos_left _ h.positive)).trans (Entry.paired (N := 1) le_rfl h.large)

theorem initial {y : ↥(box (extentBox m j))} (hi : y.val ∈ Layout.inner m j d p)
    (hv : V.Uses Ext) :
    Opening (I := A) (J := J) («S» := box (extentBox m j)) K B j (Layout.depth m j d)
      (Layout.reach m j d) (Layout.origin m j d p) (h.within hc) (pointKernel A y) V := by
  refine h.opening hc ((point_uses A y).mono (Set.singleton_subset_iff.mpr hi)) hv
    (point_sensed (h.annular hc).bundle.sensed _ ?_)
  exact (Nat.add_le_add_left (one_le_pow₀ h.positive) _).trans h.spare

theorem following (v : Entry.Bundle K j c Near P) (hv : V.Uses Ext) :
    Opening (I := I) (J := J) («S» := box (extentBox m j)) K B j (Layout.depth m j d)
      (Layout.reach m j d) (Layout.origin m j d p) (h.within hc) P V := by
  have he : Disjoint ((↑(outer m j d p) : Set Site) \ Near) Near :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2 h₂
  exact h.opening hc v.uses hv (((h.annular hc).bundle.join v he).sensed.widen h.spare)

end Position

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
