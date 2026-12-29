module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Rotate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A fixed lattice translation changes polynomial layer bounds only
by a constant. In particular every primary reading sees the full
block sum with its volume factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (fixed action)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ} (a : Observation v d w)

open Stress.Insertion.Radial (Lowest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Meet.Restart.Layer (shiftMap shiftMap_apply translate translate_norm slice_hasSum advance block)
open MeasureTheory Orbit Orbit.Moment
open Orbit renaming weight → layerWeight

theorem absolute (u : Site) (x : regular v.fixed) :
    Absolute (fun n => shiftMap v.fixed v.homogeneous u (piece x n)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ‖u‖
  intro r p hp
  refine Summable.of_nonneg_of_le (fun _ => size_nonneg ..) ?_
    ((series v.fixed x (r+1) p hp).mul_left (2 * (k+2:ℝ)^(r+1)))
  intro n
  obtain ⟨f,hf⟩ := v.representative _ (piece_local x n)
  obtain ⟨g,hg,_⟩ := shifted hf u hk.le
  have hl : Localized (n+k+1) (shiftMap v.fixed v.homogeneous u (piece x n)) := by
    unfold Localized
    rw [hg]
    exact (source v.fixed).localize_expand (T := box (n+k)) (Finset.Subset.refl _) g
  refine (hl.size_le r hp).trans ?_
  rw [shiftMap_apply,translate_norm,mul_assoc 2 (((k:ℝ)+2)^(r+1)),
    ← mul_assoc (((k:ℝ)+2)^(r+1))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg) (by norm_num)
  unfold layerWeight
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  push_cast
  nlinarith only [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) n]

theorem shift (hw : Lowest w) (u : Site) (x : regular v.fixed) :
    a.read (shiftMap v.fixed v.homogeneous u x) = a.read x := by
  have hs := absolute u x
  have ht : hs.total = shiftMap v.fixed v.homogeneous u x :=
    Subtype.ext (hs.sum.unique ((translate v.homogeneous u).hasSum (slice_hasSum v.fixed x)))
  have hl := hs.read a.controlled
  rw [ht] at hl
  have hr := (piece_absolute x).read a.controlled
  rw [piece_sum] at hr
  exact tendsto_nhds_unique hl (hr.congr fun n =>
    Finset.sum_congr rfl fun j _ => (a.local_shift hw u _ (piece_local x j)).symm)

def factor (m : ℕ) (d : ℝ) := ((width m:ℝ)^d)⁻¹ * (width m:ℝ)^3

theorem collect (hw : Lowest w) (x : regular v.fixed) :
    a.read (advance v.homogeneous v.estimates x) = factor m d * a.read x := by
  rw [advance,LinearMap.comp_apply,a.predict,block,LinearMap.sum_apply,map_sum]
  simp only [a.shift hw,Finset.sum_const,box_card,nsmul_eq_mul,Nat.cast_pow]
  rw [factor,mul_assoc]
  rfl

theorem factor_top (h : 0 < (width m:ℝ)) : factor m 3 = 1 := by
  rw [factor,Real.rpow_ofNat,inv_mul_cancel₀ (pow_pos h _).ne']

theorem factor_ne (h : 1 < (width m:ℝ)) (hd : d < 3) : factor m d ≠ 1 := by
  have he := Real.rpow_lt_rpow_of_exponent_lt h hd
  rw [Real.rpow_ofNat] at he
  exact (one_lt_inv_mul₀ (Real.rpow_pos_of_pos (zero_lt_one.trans h) d) |>.mpr he).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation
end
