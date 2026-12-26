module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Front

/-! The box count cancels exactly the volume in the square root of the variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant

variable {r k q n R g : ℕ} {D U : Finset (Fin r)} {o : Site} {d : Fin r → ℕ}
  {H : Fin r → Site → Site → ℝ} {b β ρ : ℝ} {p : ℤ} {x z : Fin r → Site}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

def total (q : ℕ) := power q + 535

theorem rate_sq (hR : 1 ≤ R) (hd : ∀ i ∈ D, 1 ≤ d i) :
    rate D R d (1/32000000)^2 = rate D R d (1/16000000) := by
  rw [← Real.rpow_natCast _ 2,rate_rpow (by positivity) hd]
  norm_num

theorem count_eq (hR : 1 ≤ R) (hd : ∀ i ∈ D, 1 ≤ d i) (b : ℝ) (n q : ℕ) :
    ((↑(n^5:ℕ):ℝ)^(214*r)) *
      ((n:ℝ)^(power q * r)*b^r / √((R:ℝ)^3*b^2)^r)^2 *
      (R:ℝ)^(3*r) * rate D R d (1/16000000) ≤
      ((n:ℝ)^(total q * r)*rate D R d (1/32000000))^2 := by
  rw [mul_pow _ (rate _ _ _ _),rate_sq hR hd]
  refine mul_le_mul_of_nonneg_right ?_ (rate_nonneg (by positivity))
  by_cases hb : b = 0
  · cases r
    · simp
    simp [hb]
  rw [div_pow,← pow_mul (√_) r, mul_comm r 2,pow_mul _ 2,Real.sq_sqrt (by positivity)]
  rw [show total q * r = power q * r + 535*r by unfold total; ring,pow_add]
  rw [Nat.cast_pow,← pow_mul (n:ℝ) 5,mul_pow _ _ r,← pow_mul (b:ℝ), mul_comm 2 r,
    pow_mul _ r,← pow_mul (R:ℝ),mul_pow _ ((n:ℝ)^(535*r)),← pow_mul _ (535*r)]
  rw [show 5*(214*r) = 535*r*2 by ring]
  exact le_of_eq (by field_simp)

def tested (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (Z : SpinConfiguration N → ℝ) (y : Fin r → Site) : ℝ :=
  ∫ σ, Z σ * appellAt i j ν R y σ ∂ν.toMeasure

theorem tested_eq {Z : SpinConfiguration N → ℝ} (hz : Tame Z) (hu : 0 < unit i j ν R)
    (D : Finset (Fin r)) (x z : Fin r → Site) :
    mixed D (tested i j ν R Z) x z = mixed D (sample i j ν Z {block (Fin r)}) x z /
      √(unit i j ν R)^r := by
  simp [tested,mixed,alt,mean_table hz hu,sum_div,mul_div_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
