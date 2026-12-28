module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Gaussian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Law

/-! Bayes' rule for the actual Gibbs and Gaussian measures. The
pinned coordinates never fluctuate. The evidence is retained for
the unobserved ones. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
open StatisticalMechanics.FixedCenter.Five
variable {K : Type} [Fintype K]
namespace Channel

variable (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    (ξ : I → Spin 2)
    (y : K → ℝ)

def input (η : I → Spin 2) := A.signal (splice S η ξ)

omit [Fintype I] in
theorem input_cont : Continuous (A.input S ξ) :=
  A.signal_cont.comp ((continuous_splice S).comp (continuous_id.prodMk continuous_const))

def reports := Heat.observed (hidden g S ξ).toMeasure (A.input S ξ) 1

def posterior := Heat.post (hidden g S ξ).toMeasure (A.input S ξ) 1 y

instance reports_probability : IsProbabilityMeasure (A.reports g S ξ) :=
  Heat.probability_observed _ (A.input_cont S ξ).measurable _

instance posterior_probability : IsProbabilityMeasure (A.posterior g S ξ y) :=
  Heat.probability_post _ (A.input_cont S ξ).measurable one_pos _

def forecast (F : (I → Spin 2) → ℝ) :=
  ∫ η, F (splice S η ξ) ∂A.posterior g S ξ y

def cov (i j : Fin 2) (a b : I) :=
  A.forecast g S ξ y (fun σ => coord i a σ * coord j b σ) -
    A.forecast g S ξ y (coord i a) * A.forecast g S ξ y (coord j b)

def moment (i j : Fin 2) (a b : I) (p : ℕ) :=
  ∫ ξ, ∫ y, |A.cov g S ξ y i j a b| ^ p ∂A.reports g S ξ ∂(pins g S).toMeasure

theorem density_eq :
    Heat.density (hidden g S ξ).toMeasure (A.input S ξ) 1 y =
      (A.tilt g S ξ y).mass 1 / fixedVacuum g S ξ 1 := by
  rw [Heat.density,integral_hidden,Tilt.mass]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  rw [A.weight_one, mul_comm]
  rfl

theorem posterior_eq (F : (I → Spin 2) → ℝ) :
    (∫ η, F η ∂A.posterior g S ξ y) =
      (A.tilt g S ξ y).moment F / (A.tilt g S ξ y).mass 1 := by
  rw [posterior,Heat.integral_post _ (A.input_cont S ξ).measurable one_pos, A.density_eq,
    integral_hidden, div_div_div_cancel_right₀ (fixed_pos g S ξ 1).ne',Tilt.moment]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [A.weight_one, mul_assoc, mul_comm (Heat.pdf _ _ _)]
  rfl

theorem cov_eq (i j : Fin 2) {a b : I} (ha : a ∉ S) (hb : b ∉ S) :
    A.cov g S ξ y i j a b * (A.tilt g S ξ y).mass 1 =
      (A.tilt g S ξ y).covariance i j a b := by
  simp only [cov,forecast,coord,splice,ite_eq_right ha,ite_eq_right hb,
    A.posterior_eq,Tilt.covariance]
  have hp := (A.tilt g S ξ y).mass_pos 1
  field_simp
  rfl


theorem cov_zero (i j : Fin 2) {a b : I} (h : a ∈ S ∨ b ∈ S) :
    A.cov g S ξ y i j a b = 0 := by
  rcases h with ha|hb
  · simp only [cov,forecast,coord,splice,ite_eq_left ha,integral_const_mul,
      integral_const,probReal_univ,one_smul,sub_self]
  simp only [cov,forecast,coord,splice,ite_eq_left hb,integral_mul_const,
    integral_const,probReal_univ,one_smul,sub_self]

theorem integral_reports (F : (K → ℝ) → ℝ) :
    (∫ y, F y ∂A.reports g S ξ) =
      (∫ y, F y * (A.tilt g S ξ y).mass 1) / fixedVacuum g S ξ 1 := by
  have hm := (A.input_cont S ξ).measurable
  rw [reports,Heat.observed_density _ hm one_pos, integral_withDensity_eq_integral_toReal_smul
    (Heat.continuous_density _ hm _).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Heat.density_pos _ hm one_pos _).le,
    A.density_eq,smul_eq_mul,mul_comm,mul_div_assoc]

theorem moment_eq (i j : Fin 2) (a b : I) (p : ℕ) :
    A.moment g S i j a b p =
      (∫ ξ, ∫ y, |A.cov g S ξ y i j a b| ^ p * (A.tilt g S ξ y).mass 1
        ∂volume ∂LeeYang.prior I 2) / vacuum g 1 := by
  rw [moment, integral_pins]
  simp only [A.integral_reports, div_mul_cancel₀ _ (fixed_pos g S _ _).ne']

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
