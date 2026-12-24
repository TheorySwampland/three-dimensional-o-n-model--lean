module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.FourierTable
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.FourierSymbol

/-! The double sum of the twist kernel against a vector table without lattice
divergence and a second vector table. It equals `ρ` times the inner product of the
tables up to a small multiple of their masses and a multiple of the masses of their
increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse

open MeasureTheory Ward
open scoped ComplexConjugate

variable {N : ℕ+} {β ρ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- Finitely many real weights on the oriented bonds. -/
abbrev Weight : Type := Fin 3 → Site →₀ ℝ

/-- The double sum of the twist kernel. -/
def twistPair (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (A B : Weight) : ℝ :=
  ∑ i, ∑ j, (A i).sum fun x s => (B j).sum fun y t => s * t * twist β ν T T i j (y - x)

/-- The inner product of two vector tables. -/
def weightPair (A B : Weight) : ℝ := ∑ i, (A i).sum fun x s => s * B i x

/-- The square sum of a vector table. -/
def total (A : Weight) : ℝ := ∑ i, mass (A i)

/-- The lattice divergence of a vector table vanishes. -/
def IsConserved (A : Weight) : Prop :=
  ∀ k, ∑ i, (1 - wave (Pi.single i 1) k) * series (A i) k = 0

/-- The phase of half a bond. -/
def halfPhase (i : Fin 3) (k : Momentum) : ℂ := Complex.exp ((k i / 2 : ℝ) * Complex.I)

theorem continuous_halfPhase (i : Fin 3) : Continuous (halfPhase i) := by
  unfold halfPhase
  fun_prop

theorem conj_halfPhase_mul (i : Fin 3) (k : Momentum) :
    conj (halfPhase i k) * halfPhase i k = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, halfPhase,
    Complex.norm_exp_ofReal_mul_I]
  simp

theorem norm_halfPhase (i : Fin 3) (k : Momentum) : ‖halfPhase i k‖ = 1 := by
  rw [halfPhase, Complex.norm_exp_ofReal_mul_I]

theorem phase_midpoint (i j : Fin 3) (k : Momentum) :
    phase (midpoint i j) k = conj (halfPhase i k) * halfPhase j k := by
  have hs : ∑ l, k l * midpoint i j l = k j / 2 - k i / 2 := by
    have h (l : Fin 3) : k l * midpoint i j l =
        k l * (Pi.single j 1 : Momentum) l / 2 - k l * (Pi.single i 1 : Momentum) l / 2 := by
      simp only [midpoint, Pi.div_apply, Pi.sub_apply, Pi.ofNat_apply]
      ring
    simp only [h, Finset.sum_sub_distrib, ← Finset.sum_div]
    simp [Pi.single_apply]
  rw [phase, hs, halfPhase, halfPhase, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

/-- Conservation in terms of the half-angle sines. -/
theorem IsConserved.sin_sum {A : Weight} (h : IsConserved A) (k : Momentum) :
    ∑ i, ((2 * Real.sin (k i / 2) : ℝ) : ℂ) * conj (halfPhase i k * series (A i) k) = 0 := by
  have he (i : Fin 3) : (1 - wave (Pi.single i 1) k) * series (A i) k =
      -Complex.I * (((2 * Real.sin (k i / 2) : ℝ) : ℂ) * (halfPhase i k * series (A i) k)) := by
    have hw : wave (Pi.single i 1) k = halfPhase i k * halfPhase i k := by
      rw [wave_single, halfPhase, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h1 : Complex.exp (-((k i / 2 : ℝ) : ℂ) * Complex.I) * halfPhase i k = 1 := by
      rw [halfPhase, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    have h2 : ((2 * Real.sin (k i / 2) : ℝ) : ℂ) = (Complex.exp (-((k i / 2 : ℝ) : ℂ) * Complex.I) -
        halfPhase i k) * Complex.I := by
      rw [halfPhase, Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin, Complex.ofReal_ofNat]
      ring
    rw [h2, hw]
    linear_combination (-series (A i) k) * h1 + (series (A i) k * halfPhase i k *
      (Complex.exp (-((k i / 2 : ℝ) : ℂ) * Complex.I) - halfPhase i k)) * Complex.I_mul_I
  have h0 := h k
  simp only [he, ← Finset.mul_sum] at h0
  have h3 := congrArg conj ((mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
  simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero] using h3

/-- The integrand of the difference of the two forms. -/
def integrand (ρ : ℝ) (F : Fin 3 → Fin 3 → Momentum → ℂ) (A B : Weight) (k : Momentum) : ℂ :=
  ∑ i, ∑ j, conj (halfPhase i k * series (A i) k) * (halfPhase j k * series (B j) k) *
    defect ρ (F i j) i j k

theorem integrand_eq {F : Fin 3 → Fin 3 → Momentum → ℂ} {A : Weight} (B : Weight)
    (hA : IsConserved A) (k : Momentum) : integrand ρ F A B k =
      (∑ i, ∑ j, conj (series (A i) k) * series (B j) k * (phase (midpoint i j) k * F i j k)) -
        (ρ : ℂ) * ∑ i, conj (series (A i) k) * series (B i) k := by
  have h1 : ∑ i, ∑ j, conj (halfPhase i k * series (A i) k) * (halfPhase j k * series (B j) k) *
      ((ρ * longitudinal i j k : ℝ) : ℂ) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have he (i : Fin 3) : conj (halfPhase i k * series (A i) k) * (halfPhase j k * series (B j) k) *
        ((ρ * longitudinal i j k : ℝ) : ℂ) =
        (halfPhase j k * series (B j) k * ((ρ * k j / momentumSq k : ℝ) : ℂ)) *
          (((2 * Real.sin (k i / 2) : ℝ) : ℂ) * conj (halfPhase i k * series (A i) k)) := by
      rw [longitudinal]
      push_cast
      ring
    simp only [he, ← Finset.mul_sum, hA.sin_sum, mul_zero]
  have h2 (i : Fin 3) : ∑ j, conj (halfPhase i k * series (A i) k) *
      (halfPhase j k * series (B j) k) * ((ρ * (if i = j then 1 else 0) : ℝ) : ℂ) =
        (ρ : ℂ) * (conj (series (A i) k) * series (B i) k) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by simp [hj.symm]]
    rw [ite_eq_left rfl, mul_one, map_mul]
    linear_combination ((ρ : ℂ) * conj (series (A i) k) * series (B i) k) * conj_halfPhase_mul i k
  simp only [integrand, defect, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    h1, h2, add_zero, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [phase_midpoint, map_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse
end
