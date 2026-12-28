module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Edge

/-!
# Pairing a marked word

Each marked point has unit cost, and each additional leg has a prescribed
cost. Only distinct marked points need separation estimates. No separation
is needed between any of the additional legs and any of the marked points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

namespace SmallWindow.Leg

theorem pair_comm (ν : ProbabilityMeasure (SpinConfiguration 2)) (X Y : Leg) :
    pair ν X Y = pair ν Y X :=
  integral_congr_ae (.of_forall fun _ => mul_comm _ _)

theorem wick_append (hν : IsFreeBoundaryState betaChi ν) {m n : ℕ}
    (P : Fin m → Leg) (X : Fin n → Leg) (b : Fin m → Fin (2 : ℕ+).val)
    (l : Fin n → Fin (2 : ℕ+).val) {d : Fin n → ℝ} {C : ℝ}
    (hC : 1 ≤ C) (hd : ∀ i, 0 ≤ d i)
    (hp : ∀ i j, i ≠ j → pair ν (P i) (P j) ≤ C)
    (hq : ∀ i j, pair ν (P i) (X j) ≤ C * d j)
    (hx : ∀ i j, pair ν (X i) (X j) ≤ C * (d i * d j)) :
    |∫ σ, (∏ i, (P i).read (b i) σ) * (∏ j, (X j).read (l j) σ) ∂ν.toMeasure| ≤
      ((((m + n : ℕ) : ℝ) + 1) * C) ^ (m + n) * ∏ j, d j := by
  let A := Fin.append P X
  let e := Fin.append (fun _ : Fin m => (1 : ℝ)) d
  have he (i) : 0 ≤ e i := by
    cases i using Fin.addCases <;> simp only [e, Fin.append_left, Fin.append_right]
    · exact zero_le_one
    · exact hd _
  have hC₀ := zero_le_one.trans hC
  have hb (i j) (hij : i < j) : pair ν (A i) (A j) ≤ C * (e i * e j) := by
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j =>
        simpa only [A, e, Fin.append_left, mul_one] using hp i j (ne_of_apply_ne _ hij.ne)
      | right j =>
        simpa only [A, e, Fin.append_left, Fin.append_right, one_mul] using hq i j
    | right i =>
      cases j using Fin.addCases with
      | left j =>
        rw [pair_comm]
        simpa only [A, e, Fin.append_left, Fin.append_right, mul_one] using hq j i
      | right j =>
        simpa only [A, e, Fin.append_right] using hx i j
  have hq' (i j) (hij : i < j) : pair ν (A i) (A j) ≤ C * e i * (C * e j) := by
    rw [mul_mul_mul_comm]
    exact (hb i j hij).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC₀ hC) (mul_nonneg (he i) (he j)))
  have hw := wick hν A (Fin.append b l) (fun i => mul_nonneg hC₀ (he i)) hq'
  rw [Finset.prod_mul_distrib, Fin.prod_const, ← mul_assoc, ← mul_pow] at hw
  simpa only [A, e, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Finset.prod_const_one, one_mul] using hw

end SmallWindow.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
