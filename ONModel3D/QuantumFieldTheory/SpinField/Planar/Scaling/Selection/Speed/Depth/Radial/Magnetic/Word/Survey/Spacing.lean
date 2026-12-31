module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Aperture

/-! The annulus of a selected leg shields it from all input
letters used by the remaining measurements. The same spacing
also separates the raw marks. -/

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

theorem isolate (hc : Mixing.Interior K) (hb : 1 < width m) (hg : 0 < g)
    (hL : 0 < L) (hd : ∀ i : Index w, width m * (g*L) ≤ (w.get i).2.1)
    (hs : Spaced g w) (h : sites K Y w ⊆ box J) (hD : 6*J ≤ D) (i : Index w) :
    let t := stop m g L (w.get i).2.1
    ∃ N ≥ L, ∃ P : Place D L N (extent m t),
      P.z = width (extent m t) • ancestor m (t+1) (w.get i).1 ∧ Isolated K Y w i P := by
  let t := stop m g L (w.get i).2.1
  let r := extent m t
  let z := width r • ancestor m (t+1) (w.get i).1
  have hz : (w.get i).1 - z ∈ box r := by
    dsimp only [z,r]
    rw [width_extent,← radius_extent]
    exact residue_mem ..
  have hp : (g:ℝ) * ((combine L r:ℝ)+r) ≤ 2*(w.get i).2.1 := by
    exact_mod_cast aperture hb hg hL (hd i)
  have hr : (combine L r:ℝ)+r ≤ 2*(w.get i).2.1 :=
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hg : (1:ℝ) ≤ g)).trans hp
  have h₁ : ‖z‖ ≤ (r:ℝ) + J := (norm_le_norm_sub_add z (w.get i).1).trans
    (add_le_add (by rw [norm_sub_rev]; exact mem_box_norm.mp hz) (room h i).1)
  have h₂ : ‖z‖ + combine L r ≤ ((D/2:ℕ):ℝ) := by
    have h₃ : (3:ℝ)*J ≤ ((D/2:ℕ):ℝ) := by exact_mod_cast (by omega : 3*J ≤ D/2)
    linarith only [hr,h₁,h₃,(room h i).2]
  obtain ⟨N,hN,P,hP⟩ := placed h₂
  have aux (j : Index w) (hj : j ≠ i) (x : Site)
      (hx : (g:ℝ) * ‖x - (w.get j).1‖ ≤ 2 * (w.get j).2.1) :
      x - P.z ∉ box (combine L r) := by
    rw [hP]
    intro hx'
    have hn : ‖(w.get j).1 - (w.get i).1‖ ≤ ‖x-(w.get j).1‖ + ((combine L r:ℝ)+r) := by
      rw [norm_sub_rev x (w.get j).1]
      refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (add_le_add le_rfl ?_)
      exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add
        (mem_box_norm.mp hx') (by rw [norm_sub_rev]; exact mem_box_norm.mp hz))
    linarith only [hs j i hj,hx,hp,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg g),
      Nat.cast_nonneg (α := ℝ) (w.get i).2.1,Nat.cast_nonneg (α := ℝ) (w.get j).2.1]
  refine ⟨N,hN,P,hP,?_,fun j hj => aux j hj _ (by simp),
    fun j hj _ hx => aux j hj _ (input_distance hc hg hL (hd j) hx hb)⟩
  rw [hP]
  exact Cut.box_subset (Nat.le_add_left ..) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
