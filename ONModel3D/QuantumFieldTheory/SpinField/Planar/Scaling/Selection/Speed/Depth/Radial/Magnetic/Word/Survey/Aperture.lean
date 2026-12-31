module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Isolate

/-! The actual ancestor fixes a translated history for each leg.
The containing window includes the full interaction range and
all sites that enter the joint experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Critical Finset Meet Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Return.Local
open Letter.Period.Magnetic.Short (snap)
open Seed (Stencil)
open scoped Classical Topology
variable {A : Type} [Fintype A] {m g k L q : ℕ} {K : Channel (width m) A}
local notation "b" => (width m:ℝ)

open Recovery.Layer.Band.Tree (combine extent width_extent)
open Digit.Hole (residue residue_mem radius_extent ancestor)
open Magnetic.Word.Cross (Place)
variable {w : List Signal.Mark} {D J : ℕ}
local notation "Y" => shell m g L

theorem placed {z : Site} {r : ℕ} (hz : ‖z‖ + combine L r ≤ ((D/2:ℕ):ℝ)) :
    ∃ N ≥ L, ∃ P : Place D L N r, P.z = z := by
  let N := 5*D+L
  refine ⟨N,Nat.le_add_left ..,⟨z,hz,?_⟩,rfl⟩
  intro x hx
  have h₁ : ‖z‖ ≤ D := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (hz.trans (Nat.cast_le.mpr (Nat.div_le_self ..)))
  have h₂ : N ≤ combine N r :=
    (Nat.le_mul_of_pos_right _ (Stress.Fixed.Construction.Mesh.Root.Block.width_pos r)).trans
      (Nat.le_add_right ..)
  refine mem_box_norm.mpr ((norm_sub_le ..).trans ((add_le_add (mem_box_norm.mp hx) h₁).trans ?_))
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr ((by dsimp [N]; omega : 4*D+D ≤ N).trans h₂)

theorem aperture (hb : 1 < width m) (hg : 0 < g) (hL : 0 < L)
    {d : ℕ} (hd : width m * (g*L) ≤ d) :
    let r := extent m (stop m g L d)
    g * (combine L r + r) ≤ 2*d := by
  let r := extent m (stop m g L d)
  have h := (dimensions hb hg hL hd).1
  rw [← width_extent] at h
  have hw : r+r ≤ L * width r :=
    (by unfold width; omega : r+r ≤ width r).trans (Nat.le_mul_of_pos_left _ hL)
  calc
    _ = g * (L * width r + (r+r)) := by rw [combine,add_assoc]
    _ ≤ g * (L * width r + L * width r) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hw _)
    _ = 2 * (width r * (g*L)) := by ring
    _ ≤ 2*d := Nat.mul_le_mul_left _ h

theorem room (h : sites K Y w ⊆ box J) (i : Index w) :
    ‖(w.get i).1‖ ≤ J ∧ ((w.get i).2.1:ℝ) ≤ J := by
  have hi := (included K Y w i).trans h
  refine ⟨mem_box_norm.mp (hi (by simp [support])),?_⟩
  have hr := (norm_le_pi_norm (axis (w.get i).2.1) 0).trans
    (mem_box_norm.mp (hi (by simp [support])))
  simpa [axis,Int.norm_eq_abs] using hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
