module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Arithmetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! # Multiplication by a reported coordinate on the prescribed annulus -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction NonGaussian MeasureTheory Filter
open Construction.Displacement.Report (Window SingleBox wall)

namespace Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ} {m n r : ℕ}

theorem weight (W : Window ν C m (6*r)) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hC : 0 ≤ C) (i : Fin m) (x : Site) :
    |W.weight i x| ≤ C / Report.unit ν r := by
  refine (W.bound i x).trans (div_le_div_of_nonneg_left hC (Report.unit_pos hν hr) ?_)
  exact Real.sqrt_le_sqrt (mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) 3)
    (Threshold.boxSum_mono hν (by omega)) (Threshold.boxSum_pos hν _).le (by positivity))

def prepend (W : Window ν C m (6*r)) (i : Fin m) (P : Monomial r) : Monomial r where
  degree := P.degree + 1
  color := Fin.cons (W.color i) P.color
  weight := Fin.cons (W.weight i) P.weight
  support := by
    intro j x hx
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Fin.cons_zero]
      apply W.support
      rw [show 3*(6*r) = 18*r by omega, show 2*(6*r) = 12*r by omega]
      exact hx
    · rw [Fin.cons_succ]
      exact P.support k x hx

theorem eval_prepend (W : Window ν C m (6*r)) (i : Fin m) (P : Monomial r)
    (σ : SpinConfiguration 2) :
    (prepend W i P).eval σ = W.signal σ i * P.eval σ := by
  change (∏ j : Fin (P.degree+1), Signal.field (box (18*r))
    (Fin.cons (α := fun _ => Site → ℝ) (W.weight i) P.weight j) (Fin.cons (α := fun _ => Fin 2) (W.color i) P.color j) σ) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Window.signal, show 3*(6*r) = 18*r by omega]
  rfl

def times (W : Window ν C m (6*r)) (i : Fin m) (P : Poly r) : Poly r where
  size := P.size
  coeff := P.coeff
  term := fun j => prepend W i (P.term j)

theorem eval_times (W : Window ν C m (6*r)) (i : Fin m) (P : Poly r)
    (σ : SpinConfiguration 2) :
    (times W i P).eval σ = P.eval σ * W.signal σ i := by
  rw [Poly.eval, Poly.eval, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change P.coeff j * (prepend W i (P.term j)).eval σ = P.coeff j * (P.term j).eval σ * _
  rw [eval_prepend]
  ring

theorem fits_times (W : Window ν C m (6*r)) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hC : 0 ≤ C) (i : Fin m) {P : Poly r} (hp : Fits ν n P)
    (hn : C ≤ (n : ℝ)) : Fits ν (n+1) (times W i P) := by
  have hp' := weaken hp (Nat.le_succ n)
  refine ⟨hp'.size, hp'.coeff, fun j =>
    ⟨Nat.succ_le_succ (hp.term j).degree, fun k x => ?_⟩⟩
  change |Fin.cons (α := fun _ => Site → ℝ) (W.weight i) (P.term j).weight k x| ≤ _
  refine Fin.cases ?_ (fun l => ?_) k
  · rw [Fin.cons_zero]
    exact (weight W hν hr hC i x).trans (div_le_div_of_nonneg_right
      (hn.trans (Nat.cast_le.mpr (Nat.le_succ n))) (Real.sqrt_nonneg _))
  · rw [Fin.cons_succ]
    exact (hp'.term j).weight l x

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
