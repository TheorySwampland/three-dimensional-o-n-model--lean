module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Dipole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Cut

/-! Ginibre's inequality for two arbitrary positive magnetic words at
the temperature of the given free row. This uses no critical limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Collision Collision.Removal Filter StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Arm NonGaussian.Dipole.Label

private def Bound (ν : State) (p n r s : List Test) : Prop :=
  2 * (value ν p n).re * (value ν r s).re ≤
    (value ν (p ++ r) (n ++ s)).re + (value ν (p ++ s) (n ++ r)).re

private theorem real_mix (a : ℝ) (x : ℂ) : ((a : ℂ) * x).re = a * x.re := by
  simp [Complex.mul_re]

variable {β : ℝ} {S : LatticeFamily}

private theorem bound {p n r s : List Test} (hβ : 0 ≤ β)
    (hp : All p) (hn : All n) (hr : All r) (hs : All s) :
    Bound (XY.freeState β) p n r s := by
  refine extend (fun l => Bound _ l n r s) (fun P => ?_) ?_ hp
  · refine extend (fun l => Bound _ (P.map spin) l r s) (fun N => ?_) ?_ hn
    · refine extend (fun l => Bound _ (P.map spin) (N.map spin) l s) (fun R => ?_) ?_ hr
      · refine extend (fun l => Bound _ (P.map spin) (N.map spin) (R.map spin) l)
          (fun T => ?_) ?_ hs
        · simp only [Bound, ← List.map_append, value_spin, siteMoment_re, labels_append]
          have h := freeState_ginibre hβ ((local_labels P).div (local_labels N))
            ((local_labels R).div (local_labels T))
          rwa [div_mul_div_comm, div_div_div_eq] at h
        · intro t l u v a b ha hb hu hv
          unfold Bound at *
          simp only [← List.append_assoc, value_left, value_right, Complex.add_re, real_mix] at hu hv ⊢
          linarith only [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
      · intro t l u v a b ha hb hu hv
        unfold Bound at *
        simp only [← List.append_assoc, value_left, value_right, Complex.add_re, real_mix] at hu hv ⊢
        linarith only [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
    · intro t l u v a b ha hb hu hv
      unfold Bound at *
      simp only [List.append_assoc, List.cons_append, value_right, Complex.add_re, real_mix] at hu hv ⊢
      linarith only [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
  · intro t l u v a b ha hb hu hv
    unfold Bound at *
    simp only [List.append_assoc, List.cons_append, value_left, Complex.add_re, real_mix] at hu hv ⊢
    linarith only [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]

/-- Arbitrary compact nonnegative smearings at the given row, with no
separation or charge-neutrality condition on the words. -/
theorem law_ginibre (hβ : 0 ≤ β) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    {p n r s : List RealTest} (hp : Windows p) (hn : Windows n) (hr : Windows r) (hs : Windows s) :
    let P := law (XY.freeState β) S z a
    2 * (moment P p n).re * (moment P r s).re ≤
      (moment P (p ++ r) (n ++ s)).re + (moment P (p ++ s) (n ++ r)).re := by
  have h := bound hβ (sample_all hS z a hp) (sample_all hS z a hn)
    (sample_all hS z a hr) (sample_all hS z a hs)
  simpa only [Bound, ← List.map_append, sample_value] using h

/-- A dipole with nonnegative compact smearings on both legs. -/
@[expose] def Dipole.Admissible (H : Dipole) : Prop := Window H.1 ∧ Window H.2

variable {H A : Dipole}

theorem law_dipoleCov_nonneg (hβ : 0 ≤ β) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (hH : H.Admissible) (hA : A.Admissible) :
    0 ≤ dipoleCov (law (XY.freeState β) S z a) H A := by
  have one {f : RealTest} (hf : Window f) : Windows [f] := by simpa [Windows]
  have h := law_ginibre hβ hS z a (one hH.1) (one hH.2) (one hA.1) (one hA.2)
  rw [dipoleCov, sub_nonneg, le_div_iff₀ (by norm_num), mul_comm _ (2 : ℝ), ← mul_assoc]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
