module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal.Shear

/-! A compact axial potential obtained by summing from a transverse
face. The terminal point is strictly outside the active region on
every lattice line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal

open Difference Critical
open Source (sampled divergence_axial)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable (L : ℕ)

def edge (x : Site) : ℝ := if -(L : ℤ) ≤ x 1 then 1 else 0

def count (x : Site) : ℝ :=
  ∑ r ∈ Finset.range (L + 1), edge L (x - middle 1 r 0)

def Wide (D : Finset Site) : Prop := ∀ x ∈ D, -(L : ℤ) ≤ x 1 ∧ x 1 ≤ L

theorem count_delta (x : Site) :
    delta 1 (count L) x = edge L x - edge L (x - endPoint 1 (L + 1) 0) := by
  have he (r : ℕ) :
      edge L (x + step 1 - middle 1 r 0) - edge L (x - step 1 - middle 1 r 0) =
        -(edge L (x - endPoint 1 (r+1) 0) - edge L (x - endPoint 1 r 0)) := by
    rw [neg_sub, middle, show x + step 1 - (endPoint 1 r 0 + step 1) =
      x - endPoint 1 r 0 by abel]
    have ha : endPoint 1 (r+1) 0 = endPoint 1 r 0 + (step 1 + step 1) := by
      simp only [endPoint, zero_add, add_smul, one_smul]
    rw [ha, show x - step 1 - (endPoint 1 r 0 + step 1) =
      x - (endPoint 1 r 0 + (step 1 + step 1)) by abel]
  rw [delta, count, count, ← Finset.sum_sub_distrib]
  simp only [he, Finset.sum_neg_distrib]
  rw [Finset.sum_range_sub (fun r => edge L (x - endPoint 1 r 0)), neg_sub]
  simp only [endPoint, zero_smul, add_zero, sub_zero]

theorem count_one {D : Finset Site} (h : Wide L D) {x : Site} (hx : x ∈ D) :
    delta 1 (count L) x = 1 := by
  obtain ⟨hl, hu⟩ := h x hx
  have he : (x - endPoint 1 (L + 1) 0) 1 < -(L : ℤ) := by
    simp only [endPoint, zero_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, step,
      Pi.single_eq_same]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    omega
  rw [count_delta, edge, edge, ite_eq_left hl, ite_eq_right (not_le.mpr he), sub_zero]

theorem count_zero_axis (x : Site) :
    count L (x + step 0) = count L x ∧ count L (x - step 0) = count L x := by
  simp [count, edge, step]

variable (a : Spacing) (m : Motion)

def integrated (i : Fin 3) (x : Site) :=
  count L x * sampled a m.axial i x

theorem derivative (i : Fin 3) (x : Site) :
    delta 1 (integrated L a m i) x = delta 1 (count L) x * sampled a m.axial i x := by
  cases m <;> simp [delta, integrated, sampled, Motion.axial, latticePoint, step, sub_mul]

theorem integrated_divergence (x : Site) :
    divergence (integrated L a m) x =
      count L x * (2 * a.val * (3 * m.weight (latticePoint a.val x))) := by
  rw [← divergence_axial a m x, divergence, divergence, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = 0
  · subst i
    rw [delta, delta, integrated, integrated, (count_zero_axis L x).1,
      (count_zero_axis L x).2, mul_sub]
  · cases m <;> simp [integrated, delta, sampled, Motion.axial, h]

def axial (D : Finset Site) : Vector := test D 1 (integrated L a m)

def traceSum (D : Finset Site) (F : Vector) : ℝ :=
  3 * ∑ y ∈ D, m.weight (latticePoint a.val y) * count L y * F 1 y

theorem axial_work (D : Finset Site) (F : Vector) (hw : Wide L D) :
    pair D F (sampled a m.axial) = pair D F (axial L a m D) +
      2 * a.val * traceSum L a m D F := by
  rw [axial, work, traceSum, pair, pair, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [turn, derivative, count_one L hw hy, one_mul, integrated_divergence, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal
end
