module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Parcel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Pair

/-! Read the upper and lower radii of every physical wall directly off the common parcel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical Reference Filter Real
open Survey (Index extentBox axis span shell thickness core)
open Contact (Parcel)
open Magnetic.Word.Cross (gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g H j D N L k : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark} {q : Spacing}
local notation "H₀" => thickness 4 j
local notation "B₀" => extentBox m j

theorem span_size (hb : 1 < width m) (hg : 8 ≤ g) (hh : 4 ≤ H₀)
    (hp : Parcel m g k j K w) (i : Index w) (L : ℕ) :
    let a := w.get i
    let n := span m g H₀ a L
    let d := a.2.1 * width L
    16*n ≤ d ∧ d ≤ 8 * width m * g * n ∧
    2*Nat.sqrt (6*B₀)*width L ≤ n ∧ n ≤ B₀ * width L := by
  intro a n d
  have hg' : 0 < g := by omega
  have hd := (hp.gaps.2.2.2 i).1
  have hq : 16*n ≤ d := (Nat.mul_le_mul_right n (by omega : 16 ≤ 2*g)).trans
    (Cube.scale_bound hb hg' hh hd L)
  have hx : axis a.2.1 ∈ box B₀ :=
    hp.inside (Survey.included K (shell m g H₀) w i (by simp [Survey.support,a]))
  have hu : a.2.1 ≤ B₀ := by
    rw [mem_box_norm,norm_axis] at hx
    exact_mod_cast hx
  refine ⟨hq,(Survey.radius_size hb hg' hh hd L).2,?_,
    (show n ≤ d by omega).trans (Nat.mul_le_mul_right _ hu)⟩
  have he : gap k H₀ ≤ H₀ / 4 := Nat.div_le_div_left
    (by omega : 4 ≤ 4*(k+1)) (by decide)
  have hv : 2 * Nat.sqrt (6*B₀) ≤ core m g H₀ a :=
    (hp.gaps.2.2.2 i).2.trans (Nat.mul_le_mul_right _ he)
  exact (Nat.mul_le_mul_right _ hv).trans (Nat.le_add_right ..)

theorem sqrt_width (m j : ℕ) :
    √((width m:ℝ)^j) ≤ 2 * Nat.sqrt (6*extentBox m j) := by
  let E := extentBox m j
  have hb : 0 < E := Nat.mul_pos (by omega) (pow_pos (width_pos m) _)
  have hh : 1 ≤ Nat.sqrt (6*E) := Nat.sqrt_pos.mpr (by omega)
  have ht := Nat.sqrt_lt'.mp (Nat.lt_succ_self (Nat.sqrt (6*E)))
  have hl : width m^j ≤ E := Nat.le_mul_of_pos_left _ (by omega)
  have hj : width m^j ≤ (2 * Nat.sqrt (6*E))^2 :=
    (hl.trans (by omega : E ≤ 6*E)).trans (ht.le.trans (Nat.pow_le_pow_left (by omega) 2))
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by exact_mod_cast hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
