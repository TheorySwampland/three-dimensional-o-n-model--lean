module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion.Factor
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion.Move

/-! Exactly one even factor occurs. Subtracting its mean leaves one
odd window, whose translated skew has a first-order displacement cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion

open MeasureTheory Filter QuantumFieldTheory.SpinField
open Planar.Stress.Fixed Planar.Stress.Fixed.Construction
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Construction.Displacement.Fold
open Planar.Stress.Fixed.Construction.Displacement.Posterior (Local)
open Planar.Scaling.Thermal hiding rate
open Detect (Row freeCube)
open Shell (mirror mirror_nonneg)
open QFTInfra.LatticeMaximalCorrelation renaming shift → slide
open scoped Topology ENNReal

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {r l R n s a b : ℕ} {i : Fin 2} {u : Site}

open Mesh.Grid (centered)

private theorem separate (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r l : ℕ) (ha : a ≤ n) (hb : b ≤ n) (ho : Odd (a+b)) :
    ∃ (i j : Fin 2) (c d : ℕ), c ≤ n ∧ d ≤ n ∧ Odd c ∧
      skew (pair ν r l a b) = skew (Magnetic.separated ν r l a b) +
        mean ν r j d • skew ((side ν r l i)^c) := by
  rw [Nat.odd_iff] at ho
  by_cases he : Even a
  · have he' := Nat.even_iff.mp he
    have h : Odd b := Nat.odd_iff.mpr (by omega)
    refine ⟨1, 0, b, a/2, hb, by omega, h, ?_⟩
    rw [pair, side_zero, side_one, Magnetic.separated, factor, factor,
      ite_eq_left he, ite_eq_right (Nat.not_even_iff_odd.mpr h)]
    funext ω
    simp only [skew, centered, Fold.flip, slide, Function.comp_apply, mean,
      signal, Nat.mul_div_cancel' (even_iff_two_dvd.mp he), Pi.mul_apply, Pi.sub_apply,
      Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have h := Nat.not_even_iff_odd.mp he
    have h' := Nat.odd_iff.mp h
    have hf : Even b := Nat.even_iff.mpr (by omega)
    refine ⟨0, 1, a, b/2, ha, by omega, h, ?_⟩
    rw [pair, side_zero, side_one, Magnetic.separated, factor, factor,
      ite_eq_right he, ite_eq_left hf]
    funext ω
    simp only [skew, centered, Fold.flip, slide, Function.comp_apply, mean,
      signal, Nat.mul_div_cancel' (even_iff_two_dvd.mp hf), Pi.mul_apply, Pi.sub_apply,
      Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem center_cost {B : ℝ} (hν : Row β ν) (h : Cost ν n r R s B) (hr : 1 ≤ r)
    (hl : r+l ≤ R) (hs : 8*R ≤ s) (ha : a ≤ n) (hb : b ≤ n) (ho : Odd (a+b)) :
    mirror ν (skew (pair ν r l a b)) s ≤
      mirror ν (skew (Magnetic.separated ν r l a b)) s + fee n 1 * (2 * (3*rate*l/s * B)) := by
  obtain ⟨i,j,c,d,hc,hd,hodd,he⟩ := separate ν r l ha hb ho
  have h₁ := local_box ((local_skew (local_separated ν r l a b)).mono
    (by omega : r+l ≤ s)) ν
  have h₂ := local_box (((local_skew (shifted_local ν r l c i)).mono
    (by omega : r+l ≤ s)).smul (mean ν r j d)) ν
  have ht := rate_pos
  have hf : 0 ≤ 3*rate*l/s := by positivity
  rw [he]
  refine (Detect.Displacement.add_le hν h₁ h₂).trans (add_le_add le_rfl ?_)
  rw [Shell.mirror_smul]
  exact mul_le_mul ((Detect.Displacement.Fold.mean_bound hν hr j d).trans (fee_le hd _))
    ((power_cost hν (by omega) (by omega) (by omega) _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h.single (by omega) i hc hodd) hf) zero_le_two))
    (mirror_nonneg ..) (fee_pos n _).le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion
end
