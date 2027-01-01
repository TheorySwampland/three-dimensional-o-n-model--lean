module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Linear

/-! The marked marginal and the pair of reference signs use the same depth and support bound as the joint terminal experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1200000

open Critical Filter Finset Real Reference TreeJet
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Contact (Words marks)
open Survey (extentBox thickness shell Index Sensed)
open Meet.Erase (inputs rows)
open Meet.Weight (start)
open Layout (budget diameter)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] {m g j : ℕ}
    {K : Channel (width m) (A × Tag.Bits)} {w : List Signal.Mark}
    {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w
local notation "B" => budget m 1
local notation "H" => Entry.cost 1 j

local notation "A₀" => A × Tag.Bits

namespace Record

variable (h : Record K g j w) (i : Index w)
include h

theorem reported [Nonempty A] :
    Sensed K (j^B) j (S := V) (I := Survey.Output Y w (A × Tag.Bits) i × Bool)
      (fun x a => Survey.reported K Y w i a.1 a.2 x) := by
  let T : Finset Site := {(w.get i).1}
  have ht : T ⊆ V := singleton_subset_iff.mpr
    (Survey.included K Y w i (by simp [Survey.support]))
  let a : ↥T := ⟨(w.get i).1,mem_singleton_self _⟩
  let f (x : ↥T → A₀) (b : Bool) :=
    if b = (x a).2 (w.get i).2.2 then (1:ℝ) else 0
  have hf : Survey.privateLaw f := by
    exact ⟨fun x b => by unfold f; split <;> simp,fun x => by simp [f]⟩
  have hj : H + T.card ≤ j^B := by
    have h₁ : 1 ≤ H := one_le_pow₀ (by have := h.large'; omega)
    simpa only [T,card_singleton] using (Nat.add_le_add_left h₁ H).trans h.spare
  have he := (h.draw i).attach ht hf hj
  simp only [f,mul_ite,mul_one,mul_zero] at he
  exact he

theorem compared :
    Sensed K (j^B) j (S := V) (I := Bool) (fun x b => Survey.compared K Y w i b x) := by
  let T : Finset Site := {0,Survey.axis (w.get i).2.1}
  have ht : T ⊆ V := by
    intro x hx
    exact Survey.included K Y w i (by
      simp only [T,mem_insert,mem_singleton] at hx
      simp only [Survey.support,mem_insert]; tauto)
  let a : ↥T := ⟨0,mem_insert_self ..⟩
  let b : ↥T := ⟨Survey.axis (w.get i).2.1,mem_insert_of_mem (mem_singleton_self _)⟩
  let f (x : ↥T → A₀) (z : Bool) :=
    if z = ((x a).2 0 == (x b).2 0) then (1:ℝ) else 0
  have hf : Survey.privateLaw f := by
    exact ⟨fun x z => by unfold f; split <;> simp,fun x => by simp [f]⟩
  have hj : T.card ≤ j^B := by
    have h₁ : 1 ≤ H := one_le_pow₀ (by have := h.large'; omega)
    have h₂ : T.card ≤ 2 := by
      refine (card_insert_le ..).trans ?_
      rw [card_singleton]
    exact h₂.trans ((show 2 ≤ H+H by omega).trans h.spare)
  exact Sensed.lower ht hj hf

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
