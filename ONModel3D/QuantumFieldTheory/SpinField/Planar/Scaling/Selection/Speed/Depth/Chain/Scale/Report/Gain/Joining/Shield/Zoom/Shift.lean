module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ancestor.Integer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Outside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Shift the ordered trial to a shorter chart without changing normalized
centers. The strict half-cell bound identifies every integer ancestor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter.Physical (indexDecidable stopDecidable)
open Frontier.Letter.Physical.Window (chosen region send send_level send_member)
open Frontier.Letter.Physical.Ancestor (names)
open Shield.Lattice (Space size size_pos size_later point point_eq locate axis_dist lattice_gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos index)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m N ℓ j k n l d : ℕ} {L R : Experiment.Layout m} {Λ : Finset Site}
    (h : Experiment.Extends (region L Λ) R n) {S : Finset R.Index} {x : L.Index}

theorem shift_size (hd : d ≤ N) (i : ℕ) :
    size m ℓ N (d+i) = size m ℓ (N-d) i := by
  have hu : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  have hs : 0 < (Shield.Lattice.stride m ℓ (N-d):ℝ) :=
    Nat.cast_pos.mpr (Shield.Lattice.stride_pos ..)
  rw [Nat.add_comm d,size_later]
  have h₁ : Shield.Lattice.stride m ℓ N =
      Shield.Lattice.stride m ℓ (N-d) * (width m)^d := by
    simp only [Shield.Lattice.stride,Experiment.Layout.radius_width,mul_assoc,← pow_add,
      Nat.sub_add_cancel hd]
  unfold size Shield.Lattice.tick
  rw [h₁,Nat.cast_mul,Nat.cast_pow]
  field_simp

theorem shift_point (hn : n+1 ≤ N) (hx : x ∈ chosen h S) :
    point R ℓ N (send h x) = point L ℓ (N-(n+1)) x := by
  have hs : R.slot (send h x) = L.slot x := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    rfl
  rw [point,point,send_level h hx,shift_size hn,hs]

def address (L : Experiment.Layout m) (ℓ j : ℕ) (x : L.Index) :=
  index 0 (Experiment.Layout.radius m ℓ j) (L.position ℓ x)

theorem adjacent (L : Experiment.Layout m) (ℓ N j : ℕ) (x : L.Index) :
    dist (point L ℓ N x) (Shield.Lattice.axis (size m ℓ N j) (address L ℓ j x)) <
      size m ℓ N j / 2 := by
  rw [← point_eq]
  exact locate (L.position ℓ x) j

theorem shift_address (hn : n+1 ≤ N) (hx : x ∈ chosen h S) (j : ℕ) :
    address R ℓ (n+1+j) (send h x) = address L ℓ j x := by
  have h₁ := adjacent R ℓ N (n+1+j) (send h x)
  rw [shift_point h hn hx,shift_size hn] at h₁
  have h₂ := adjacent L ℓ (N-(n+1)) j x
  rw [dist_comm] at h₁
  have hd := (dist_triangle _ _ _).trans_lt (add_lt_add h₁ h₂)
  rw [axis_dist (size_pos ..),add_halves] at hd
  by_contra he
  exact hd.not_ge (le_mul_of_one_le_right (size_pos ..).le (lattice_gap he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
