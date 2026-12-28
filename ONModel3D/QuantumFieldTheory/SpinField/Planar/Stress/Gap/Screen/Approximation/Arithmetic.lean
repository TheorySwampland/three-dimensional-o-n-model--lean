module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Single

/-! # Arithmetic of magnetic window polynomials -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction NonGaussian MeasureTheory Filter
open Construction.Displacement.Report (Window SingleBox wall)

namespace Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ} {m n r : ℕ}

variable {l : ℕ} {P Q : Poly r}

/-- A common integer controls size, degree, coefficients, and normalized weights. -/
abbrev Fits (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (P : Poly r) : Prop :=
  P.Bound ν n n

theorem weaken (h : Fits ν n P) (hn : n ≤ l) : Fits ν l P := by
  have hm : (n : ℝ) ≤ l := Nat.cast_le.mpr hn
  exact ⟨h.size.trans hn, fun i => (h.coeff i).trans hm, fun i =>
    ⟨(h.term i).degree.trans hn, fun j x => ((h.term i).weight j x).trans
      (div_le_div_of_nonneg_right hm (Real.sqrt_nonneg _))⟩⟩

def scalar (r : ℕ) (a : ℝ) : Poly r where
  size := 1
  coeff := fun _ => a
  term := fun _ => ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j⟩

theorem fits_scalar {a : ℝ} (hn : 1 ≤ n) (ha : |a| ≤ (n : ℝ)) :
    Fits ν n (scalar r a) :=
  ⟨hn, fun _ => ha, fun _ => ⟨Nat.zero_le _, fun j => Fin.elim0 j⟩⟩

theorem eval_scalar (a : ℝ) (σ : SpinConfiguration 2) : (scalar r a).eval σ = a := by
  change (∑ _i : Fin 1, a * ∏ j : Fin 0, Signal.field (box (18*r)) (Fin.elim0 j)
    (Fin.elim0 j) σ) = a
  rw [Fin.sum_univ_one, Fin.prod_univ_zero, mul_one]

def join (P Q : Poly r) : Poly r where
  size := P.size + Q.size
  coeff := Fin.append P.coeff Q.coeff
  term := Fin.append P.term Q.term

theorem fits_join (hP : Fits ν n P) (hQ : Fits ν l Q) : Fits ν (n+l) (join P Q) := by
  have hp := weaken hP (Nat.le_add_right n l)
  have hq := weaken hQ (Nat.le_add_left l n)
  refine ⟨Nat.add_le_add hP.size hQ.size, ?_, ?_⟩
  · intro i
    refine Fin.addCases (m := P.size) (n := Q.size) (fun j => ?_) (fun j => ?_) i
    · simpa only [join, Fin.append_left] using hp.coeff j
    · simpa only [join, Fin.append_right] using hq.coeff j
  · intro i
    refine Fin.addCases (m := P.size) (n := Q.size) (fun j => ?_) (fun j => ?_) i
    · simpa only [join, Fin.append_left] using hp.term j
    · simpa only [join, Fin.append_right] using hq.term j

theorem eval_join (P Q : Poly r) (σ : SpinConfiguration 2) :
    (join P Q).eval σ = P.eval σ + Q.eval σ := by
  change (∑ i : Fin (P.size + Q.size), Fin.append P.coeff Q.coeff i *
    (Fin.append P.term Q.term i).eval σ) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
