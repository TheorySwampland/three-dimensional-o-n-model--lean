module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free

/-! A finite-strength star with its centre at a marked vertex. Rotating
all spins in the star leaves the weight unchanged and multiplies its
complex reading by the common phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

open MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian
open scoped ComplexConjugate

variable {V : Type}

/-- Star interaction, before multiplying by the pinning parameter. -/
def score (A : Finset V) (a : V) (z : V → Circle) : ℝ :=
  ∑ x ∈ A, XY.re (z x / z a)

def weight (A : Finset V) (a : V) (t : ℝ) (z : V → Circle) : ℝ :=
  Real.exp (t * score A a z)

def phase (σ : SpinConfiguration 2) : Site → Circle := XY.point ∘ σ

def mark (A : Finset Site) (a : Site) (t : ℝ) (σ : SpinConfiguration 2) : ℂ :=
  (phase σ a : ℂ) * weight A a t (phase σ)

def mean (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site) (a : Site) (t : ℝ) : ℝ :=
  ∫ σ, weight A a t (phase σ) ∂ν.toMeasure

def joint (ν : ProbabilityMeasure (SpinConfiguration 2)) (A B : Finset Site)
    (a b : Site) (t : ℝ) : ℝ :=
  ∫ σ, weight A a t (phase σ) * weight B b t (phase σ) ∂ν.toMeasure

theorem continuous_score (A : Finset V) (a : V) : Continuous (score A a) :=
  continuous_finsetSum _ fun x _ =>
    XY.continuous_re.comp ((continuous_apply x).div' (continuous_apply a))

theorem continuous_weight (A : Finset V) (a : V) (t : ℝ) : Continuous (weight A a t) :=
  ((continuous_score A a).const_mul t).rexp

theorem continuous_phase : Continuous phase :=
  continuous_pi fun x => XY.point.continuous.comp (continuous_apply x)

theorem continuous_mark (A : Finset Site) (a : Site) (t : ℝ) : Continuous (mark A a t) :=
  (continuous_subtypeVal.comp ((continuous_apply a).comp continuous_phase)).mul
    (Complex.continuous_ofReal.comp ((continuous_weight A a t).comp continuous_phase))

theorem mean_pos (ν : ProbabilityMeasure (SpinConfiguration 2))
    (A : Finset Site) (a : Site) (t : ℝ) : 0 < mean ν A a t :=
  integral_exp_pos (((continuous_weight A a t).comp continuous_phase).integrable_of_hasCompactSupport
    (.of_compactSpace _))

theorem joint_pos (ν : ProbabilityMeasure (SpinConfiguration 2))
    (A B : Finset Site) (a b : Site) (t : ℝ) : 0 < joint ν A B a b t := by
  have hc := ((continuous_weight A a t).comp continuous_phase).mul
    ((continuous_weight B b t).comp continuous_phase)
  have h : Integrable (fun σ => weight A a t (phase σ) * weight B b t (phase σ)) ν.toMeasure :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [joint, weight, ← Real.exp_add] at h ⊢
  exact integral_exp_pos h

theorem pair_formula (ν : ProbabilityMeasure (SpinConfiguration 2))
    (A B : Finset Site) (a b : Site) (t : ℝ) :
    Dipole.realPair ν (mark A a t) (mark B b t) =
      ∫ σ, XY.re (phase σ a / phase σ b) *
        (weight A a t (phase σ) * weight B b t (phase σ)) ∂ν.toMeasure := by
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [mark, map_mul, Complex.conj_ofReal, div_eq_mul_inv, Circle.coe_mul,
    Circle.coe_inv_eq_conj, XY.re]
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate
end
