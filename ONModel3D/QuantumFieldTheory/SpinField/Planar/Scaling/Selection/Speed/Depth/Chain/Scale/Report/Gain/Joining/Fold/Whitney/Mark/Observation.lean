module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Raised
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Opening
import Mathlib.Tactic.Positivity

/-! One sparse experiment includes each original thin ring, the corresponding bottom letter and the joint family. The two reference sites need only a depth-zero observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index axis Sensed)
open Expense (pointKernel)
open Layout (budget)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j k : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark}
    {mark : Fin 2 → A → ℝ}
    (h : Expense.Record K g j w) (i : Index w)
local notation "Y" => Entry.thin m g j
local notation "S" => Survey.sites K Y w
local notation "B" => budget m 1
local notation "a" => w.get i

abbrev ring := Entry.sample K (Y a) (h.single i).within

def center (K : Channel (width m) A) (g j : ℕ) (w : List Signal.Mark) (i : Index w) :
    ↥(Survey.sites K (Entry.thin m g j) w) :=
  ⟨(w.get i).1,Exchange.Lift.member (K₀ := K) (g := g) (j := j) i⟩

def point (K : Channel (width m) A) (g j : ℕ) (w : List Signal.Mark) (i : Index w) :=
  pointKernel A (center K g j w i)

def reference (K : Channel (width m) A) (g j : ℕ) (w : List Signal.Mark) (i : Index w) :=
  let U := Entry.thin m g j
  let f : ↥(Survey.sites K U w) := ⟨0,Survey.included K U w i (by simp [Survey.support])⟩
  let v : ↥(Survey.sites K U w) :=
    ⟨axis (w.get i).2.1,Survey.included K U w i (by simp [Survey.support])⟩
  (pointKernel A f).join (pointKernel A v)

variable [Nonempty A]

theorem rings :
    Sensed K (j^B) j (Kernel.independent
      (I := fun i : Index w => Entry.Output A (Y (w.get i))) (fun i => ring h i)).prob := h.joint

theorem one : Sensed K (j^B) j (ring h i).prob :=
  h.draw i |>.widen ((Nat.le_add_right ..).trans h.spare)

omit [Nonempty A] in
include h in
theorem spare : 1 + 1 ≤ j^B := by
  have hl : 1 ≤ Entry.cost 1 j := one_le_pow₀ ((by decide : 1 ≤ 2).trans h.large')
  exact (Nat.add_le_add hl hl).trans h.spare

theorem together : Sensed K (j^B) j ((ring h i).join (point K g j w i)).prob := by
  have hl : 1 ≤ Entry.cost 1 j := one_le_pow₀ ((by decide : 1 ≤ 2).trans h.large')
  exact Expense.point_sensed (h.draw i) (center K g j w i)
    ((Nat.add_le_add le_rfl hl).trans h.spare)

omit [Nonempty A] in
include h in
theorem pair : Sensed K (j^B) 0 (reference K g j w i).prob := by
  let f : ↥S := ⟨0,Survey.included K Y w i (by simp [Survey.support])⟩
  let v : ↥S := ⟨axis (a).2.1,Survey.included K Y w i (by simp [Survey.support])⟩
  have hh : Sensed K 1 0 (pointKernel A f).prob := by
    rw [Sensed]
    let x : ↥({(0:Site)} : Finset Site) := ⟨0,mem_singleton_self _⟩
    refine ⟨{0},singleton_subset_iff.mpr f.property,by simp,
      (pointKernel A x).prob,(pointKernel A x).privateLaw,?_⟩
    rfl
  exact Expense.point_sensed hh v (spare h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark
end
