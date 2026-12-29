module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Moment.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The axial price at the moving radius is uniformly bounded after
normalization. Only the starting index of the estimate depends on the
physical radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial)
open QFTInfra.Foundation QFTInfra.CFT
open Equator.Rigid (Measured line factor tendsto_axial line_of_scales)
open Equator.Law (dimension)
open scoped Topology

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ}

theorem moment_axis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hh : 0 < gain Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Spacing, ∀ᶠ i in atTop,
      let a := reciprocal (u i) (h.pos i)
      let b := (scale ν S f Q hh a).val * s.val ^ dimension f Q
      b*b*axial ν ⌈s.val/a.val⌉₊ ≤ C := by
  let C := gain Q ^ 2 * (2 * line Q 1)
  refine ⟨|C|+1,by positivity,fun s => ?_⟩
  have hs := s.property
  have hratio := (tendsto_nat_ceil_mul_div_atTop hs.le).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp h.strict.tendsto_atTop)
  have ht := tendsto_axial hν hS hf h.pos h.strict.tendsto_atTop h.limit.1
    (m := fun i => ⌈s.val * (u i:ℝ)⌉₊) hs hratio
  have hsc := (hw.primary hν hS hf h.cluster).2.1
  rw [line_of_scales hν hS hf h.cluster hsc _ hs] at ht
  have hb := ht.const_mul (gain Q ^ 2 * (s.val ^ dimension f Q)^2)
  have hx : (s.val ^ dimension f Q)^2 * s.val ^ (-2 * dimension f Q) = 1 := by
    rw [← Real.rpow_mul_natCast hs.le,← Real.rpow_add hs]
    rw [show dimension f Q * (↑(2 : ℕ):ℝ) + -2 * dimension f Q = 0 by push_cast; ring,
      Real.rpow_zero]
  have he : gain Q ^ 2 * (s.val ^ dimension f Q)^2 *
      (2 * (line Q 1 * s.val ^ (-2 * dimension f Q))) = C := by
    unfold C
    calc
      _ = gain Q ^ 2 * (2 * line Q 1) *
          ((s.val ^ dimension f Q)^2 * s.val ^ (-2 * dimension f Q)) := by ring
      _ = _ := by rw [hx,mul_one]
  rw [he] at hb
  filter_upwards [hb.eventually_le_const (show C < |C|+1 by
    exact (le_abs_self C).trans_lt (lt_add_one _))] with i hi
  dsimp only [scale,reciprocal]
  rw [div_inv_eq_mul]
  exact le_trans (le_of_eq (by unfold factor reciprocal; ring)) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
