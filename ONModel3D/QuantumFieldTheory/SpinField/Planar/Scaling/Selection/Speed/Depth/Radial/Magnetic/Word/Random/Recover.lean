module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Ancestor

/-! A reduced history recovers all original letters outside the omitted strip. Fill the unobserved letters arbitrarily. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random

open Critical Finset WordJet
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Magnetic.Word.Cross (Full Reduced Inner Outer Place near far trim Push)
open Magnetic.Word.Survey (Sheet)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] {D R p n L N : ℕ}
    (hp : p ≤ n) (hn : n ≤ L) (hL : L ≤ N) (P : Place D L N R)
local notation "Ω" => Full A A R L N
local notation "Ξ" => Reduced A A R p n L N

def recover (y : Ξ) : Sheet D A := fun j =>
  if j.val-P.z ∈ box (combine p R) then
    P.view (representative (near ∘ trim hp hn hL) (near y) : Ω) j
  else P.view (representative (far ∘ trim hp hn hL) (far y) : Ω) j

omit [Fintype A] in
include hp in
theorem outside {j : ↥(box (4*D))} (hj : j.val-P.z ∉ box (combine n R)) :
    j.val-P.z ∉ box (combine p R) :=
  fun hh => hj (Cut.box_subset (Nat.add_le_add_right (Nat.mul_le_mul_right _ hp) _) hh)

theorem recovered_inner (x : Ω) (j : ↥(box (4*D))) (hj : j.val-P.z ∈ box (combine p R)) :
    P.view x j = recover hp hn hL P (trim hp hn hL x) j := by
  have hi : Inner p (fun y : Ω => P.view y j) := fun _ _ h => h _ hj
  rw [recover,ite_eq_left hj]
  exact select (hi.reads hp hn hL) x

theorem recovered_outer (x : Ω) (j : ↥(box (4*D))) (hj : j.val-P.z ∉ box (combine n R)) :
    P.view x j = recover hp hn hL P (trim hp hn hL x) j := by
  have hi : Outer n (fun y : Ω => P.view y j) := fun _ _ _ h => h _ hj
  rw [recover,ite_eq_right (outside hp P hj)]
  exact select (hi.reads hp hn hL) x

theorem switch_inner (x y : Ξ) (j : ↥(box (4*D))) (hj : j.val-P.z ∈ box (combine p R)) :
    recover hp hn hL P (Cross.exchange x y) j = recover hp hn hL P y j := by
  simp only [recover,ite_eq_left hj]
  rfl

theorem switch_outer (x y : Ξ) (j : ↥(box (4*D))) (hj : j.val-P.z ∉ box (combine n R)) :
    recover hp hn hL P (Cross.exchange x y) j = recover hp hn hL P x j := by
  simp only [recover,ite_eq_right (outside hp P hj)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random
end
