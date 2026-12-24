module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Result

/-! Bond midpoints split the phase of a symbol into one factor for each of the
two bonds. The averages of the twist kernel converge to its symbol in this
convention, and half-angle sines are lattice increments of the phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

open Filter MeasureTheory
open scoped ComplexConjugate Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N} {k : Momentum}

/-- Half of the phase increment along one axis. -/
def half (i : Fin 3) (k : Momentum) : ℂ := Complex.exp (Complex.I * ((-(k i / 2) : ℝ) : ℂ))

@[simp] theorem norm_half (i : Fin 3) (k : Momentum) : ‖half i k‖ = 1 := by
  rw [half, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem phase_midpoint (i j : Fin 3) (k : Momentum) :
    phase (midpoint i j) k = conj (half i k) * half j k := by
  rw [phase, half, half, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  have h (l : Fin 3) : ∑ m, k m * ((Pi.single l 1 : Momentum) m) = k l := by
    simp [Pi.single_apply]
  have he : ∑ m, k m * midpoint i j m = (k j - k i) / 2 := by
    rw [← h j, ← h i, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [midpoint, Pi.div_apply, Pi.sub_apply, Pi.ofNat_apply]
    ring
  rw [he, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The averages of the twist kernel converge to its symbol. -/
theorem tendsto_twist (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (hS : S.adjoint = -S)
    (hk : k ∈ zone) (h0 : k ≠ 0) (i j : Fin 3) :
    Tendsto (fun n => conj (half i k) * half j k * transform (twist β ν T S i j) (fejer n) k) atTop
      (𝓝 (twistSymbol β ν T S i j k)) := by
  obtain ⟨C,B,h,_⟩ := twist_estimates hβ hν hT hS i j
  rw [twistSymbol, symbol, phase_midpoint]
  exact (tendsto_fejer_transform h hk h0).const_mul _

theorem sin_mul_half (i : Fin 3) (k : Momentum) :
    ((Real.sin (k i / 2) : ℝ) : ℂ) * conj (half i k) = slope k (i,i) / (2 * Complex.I) := by
  have h1 : conj (half i k) = Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [half, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    push_cast
    ring
  have h2 : slope k (i,i) = Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I)^2 - 1 := by
    rw [slope, wave_eq, ← Complex.exp_natCast_mul]
    congr 2
    have h : ∑ l, k l * (((-vec (i,i)) l : ℤ) : ℝ) = -k i := by simp [vec, Pi.single_apply]
    rw [h]
    push_cast
    ring
  have h3 : Complex.exp (-(((k i / 2 : ℝ) : ℂ)) * Complex.I) *
      Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [h1, h2, Complex.ofReal_sin, Complex.sin]
  generalize Complex.exp (-(((k i / 2 : ℝ) : ℂ)) * Complex.I) = a at *
  generalize Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I) = b at *
  rw [eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  linear_combination (a * b - b^2) * Complex.I_sq - h3

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
