module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The common terminal diameter fits about the marker and about both endpoints of the reference pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1200000

open Critical Filter Finset Real Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox thickness shell Index Sensed axis)
open Layout (budget diameter smallBox outer)
open Meet.Erase (inputs)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w
local notation "B" => budget m 1
local notation "H" => Entry.cost 1 j
local notation "S" => box (extentBox m j)
namespace Record
variable (h : Record K g j w) (i : Index w)
local notation "a" => w.get i
local notation "d" => diameter (aperture m g) a
local notation "D" => (Prod.fst (Prod.snd (w.get i)) : ℕ)
local notation "r" => axis D
include h

theorem room : Layout.Room m j d := by simpa only [pow_one] using (h.position i).room

omit h in
theorem limited : 128 * width m * (g+1) * d ≤ D := by
  have he := Layout.diameter_le (aperture m g) a
  change (d:ℝ) ≤ (128*(width m:ℝ)*((g:ℝ)+1))⁻¹ * D at he
  have hp : 0 < 128*(width m:ℝ)*((g:ℝ)+1) := by have := width_pos m; positivity
  exact_mod_cast (le_inv_mul_iff₀ hp).mp he

theorem lower : (D:ℝ) ≤ 256 * width m * ((g:ℝ)+1) * d := by
  have hp : 0 < 128*(width m:ℝ)*((g:ℝ)+1) := by have := width_pos m; positivity
  have he := (inv_mul_lt_iff₀ hp).mp
    (show (128*(width m:ℝ)*((g:ℝ)+1))⁻¹ * D < (d:ℝ)+1 from Nat.lt_floor_add_one _)
  have hd : (1:ℝ) ≤ d := Nat.one_le_cast.mpr (by have := (h.room i).minimum; omega)
  linarith only [he,mul_le_mul_of_nonneg_left hd hp.le]

theorem small : 2*d ≤ D := by
  have hm : 2 ≤ 128 * width m * (g+1) :=
    (by have := h.base; omega : 2 ≤ 128*width m).trans (Nat.le_mul_of_pos_right _ (by omega))
  exact (Nat.mul_le_mul_right _ hm).trans (limited (m := m) (g := g) i)

theorem fits : Position m j d a.1 :=
  ⟨h.room i,(by have := h.small i; omega : d ≤ D).trans (h.upper i),
    (h.position i).center_le,h.large⟩

theorem zero : Position m j d 0 :=
  ⟨h.room i,(h.fits i).upper,by rw [norm_zero]; positivity,h.large⟩

theorem axial : Position m j d r := by
  refine ⟨h.room i,(h.fits i).upper,?_,h.large⟩
  rw [Magnet.norm_axis]
  exact Nat.cast_le.mpr ((h.upper i).trans (Nat.mul_le_mul_right _ (by omega)))

theorem separate :
    Disjoint (outer m j d 0 : Set Site) (outer m j d r : Set Site) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have he := (norm_le_norm_sub_add r x).trans
    (add_le_add (by rw [norm_sub_rev]; exact (h.room i).limit hy : ‖r-x‖ ≤ (d:ℝ)/2)
      (by simpa only [sub_zero] using (h.room i).limit hx : ‖x‖ ≤ (d:ℝ)/2))
  rw [Magnet.norm_axis] at he
  have hd : D ≤ d := Nat.cast_le.mp (by linarith only [he] : (D:ℝ) ≤ d)
  have := h.small i
  have := (h.room i).minimum
  omega

theorem core : d ≤ Survey.core m g (thickness 4 j) a := by
  have ht : 4 ≤ thickness 4 j := by
    have := h.large'
    rw [thickness,max_eq_right (by omega)]
    exact (by decide : 4 ≤ 2^4).trans (Nat.pow_le_pow_left this 4)
  have he := (Survey.core_size («a» := a) h.base h.positive ht (h.parcel.gaps.2.2.2 i).1).2
  have hd : 8 * width m * g ≤ 128 * width m * (g+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (by omega)
  exact Nat.le_of_mul_le_mul_left (((Nat.mul_le_mul_right _ hd).trans (limited (m := m) (g := g) i)).trans he)
    (Nat.mul_pos (Nat.mul_pos (by decide) (width_pos _)) h.positive)

theorem outside {x : Site} (hx : x ∈ inputs K (Y a).2 (Y a).1) :
    x ∉ outer m j d a.1 := by
  intro hy
  refine Survey.inner_clear h.interior hx (Survey.core_field ?_)
  exact (Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box _ _ _).mpr
    (((h.room i).limit hy).trans
      ((half_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (h.core i))))

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
