module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Two nonnegative sources of opposite charge on a finite spin system.
The estimate is stated with the real part of the integrated exponential,
so positivity of a complex integrand is never required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory
open scoped ComplexConjugate

variable {N : ℕ+} {T : Type}

def coord (i j : Fin N) (s : Spin N) : ℂ :=
  (s.val i : ℂ) + Complex.I * (s.val j : ℂ)

theorem continuous_coord (i j : Fin N) : Continuous (coord i j) := by
  have h (k : Fin N) : Continuous fun s : Spin N => (s.val k : ℂ) :=
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj k).continuous.comp continuous_subtypeVal)
  exact (h i).add ((h j).const_mul _)

variable [Fintype T]

def source (i j : Fin N) (p : T → ℝ) (η : T → Spin N) : ℂ :=
  ∑ x, (p x : ℂ) * coord i j (η x)

theorem continuous_source (i j : Fin N) (p : T → ℝ) : Continuous (source i j p) :=
  continuous_finsetSum _ fun x _ => ((continuous_coord i j).comp (continuous_apply x)).const_mul _

theorem source_add (i j : Fin N) (p q : T → ℝ) (η : T → Spin N) :
    source i j (p+q) η = source i j p η + source i j q η := by
  simp only [source,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]

theorem source_smul (i j : Fin N) (p : T → ℝ) (t : ℝ) (η : T → Spin N) :
    source i j (t • p) η = (t : ℂ) * source i j p η := by
  simp only [source,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]

theorem source_add_conj (i j : Fin N) (p : T → ℝ) (η : T → Spin N) :
    source i j p η + conj (source i j p η) = ↑(2 * ∑ x, p x * (η x).val i : ℝ) := by
  simp only [source,coord,map_sum,map_mul,map_add,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_ofNat,← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def HasPairBound (ν : ProbabilityMeasure (T → Spin N)) (i j : Fin N) : Prop :=
  ∀ p q : T → ℝ, 0 ≤ p → 0 ≤ q →
    (∫ η, Complex.exp (source i j p η + conj (source i j q η)) ∂ν.toMeasure).re ≤
      Real.exp (2 * ∑ x, ∑ y, p x * q y * ∫ η, (η x).val i * (η y).val i ∂ν.toMeasure)

variable {ν : ProbabilityMeasure (T → Spin N)} {i j : Fin N}

/-- Equal sources recover the real moment generating function
with the same spin law and the sharp factor one half. -/
theorem HasPairBound.real_exp (h : HasPairBound ν i j) (p : T → ℝ) (hp : 0 ≤ p) :
    (∫ η, Real.exp (∑ x, p x * (η x).val i) ∂ν.toMeasure) ≤
      Real.exp ((∑ x, ∑ y, p x * p y * ∫ η, (η x).val i * (η y).val i ∂ν.toMeasure) / 2) := by
  let a (x) := p x / 2
  have ha : 0 ≤ a := fun x => div_nonneg (hp x) (by norm_num)
  have h1 (η : T → Spin N) : source i j a η + conj (source i j a η) =
      ↑(∑ x, p x * (η x).val i : ℝ) := by
    rw [source_add_conj,Finset.mul_sum]
    exact congrArg Complex.ofReal (Finset.sum_congr rfl fun x _ => by unfold a; ring)
  have h2 := h a a ha ha
  simp only [h1,← Complex.ofReal_exp,integral_complex_ofReal,Complex.ofReal_re] at h2
  refine h2.trans_eq (congrArg Real.exp ?_)
  rw [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by unfold a; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
