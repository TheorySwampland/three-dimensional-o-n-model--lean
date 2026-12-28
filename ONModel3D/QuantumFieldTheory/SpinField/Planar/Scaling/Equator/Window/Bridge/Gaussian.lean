module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Likelihood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Avoid

/-! An observed finite XY graph with pinned spins and any
balanced Gaussian table is exactly a tilted graph. No bound on
the precision is required for this identity. -/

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
    (ξ : I → Spin 2) (y : K → ℝ)

theorem likelihood_splice (q : I → ℝ) (η : I → Spin 2) :
    (A.likelihood y (freeze S q) (splice S η ξ) : ℂ) =
      A.likelihood y (freeze S 0) ξ *
        Complex.exp (linear (off S (A.external y)) (spin q η)) := by
  simp only [likelihood, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub, pairing]
  rw [A.external_splice, add_sub_assoc, Complex.exp_add]
  ring

def weight (q : I → ℝ) (η : I → Spin 2) :=
  density g q (splice S η ξ) * A.likelihood y q (splice S η ξ)

omit [Fintype I] in
theorem joint_cont : Continuous
    (fun p : (I → Spin 2) × (K → ℝ) × (I → ℝ) × (I → Spin 2) =>
      A.weight g S p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hs : Continuous (fun p : (I → Spin 2) × (K → ℝ) × (I → ℝ) × (I → Spin 2) =>
      splice S p.2.2.2 p.1) := (continuous_splice S).comp
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk continuous_fst)
  exact ((density_cont g).comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
    hs)).mul (A.likelihood_cont.comp ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk hs)))

def tilt : Tilt g S where
  weight := A.weight g S ξ y
  field := field g S (fixed S ξ) + off S (A.external y)
  scale := fixedFactor g S ξ * A.likelihood y (freeze S 0) ξ
  pos := mul_pos (factor_pos g S ξ) (A.likelihood_pos ..)
  joint := (A.joint_cont g S).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  positive q η := mul_pos (density_pos g q _) (A.likelihood_pos ..)
  formula := by
    intro q η
    rw [action_add,Complex.exp_add,weight,Complex.ofReal_mul,Complex.ofReal_mul,
      ← field_density, A.likelihood_splice]
    ring

theorem weight_one (η : I → Spin 2) :
    (A.tilt g S ξ y).weight 1 η =
      density g 1 (splice S η ξ) * Heat.pdf 1 (A.signal (splice S η ξ)) y := by
  change A.weight g S ξ y 1 η = _
  rw [weight,A.likelihood_one]

theorem evidence_cont : Continuous
    (fun p : (I → Spin 2) × (K → ℝ) × (I → ℝ) =>
      (A.tilt g S p.1 p.2.1).mass p.2.2) := by
  change Continuous (fun p : (I → Spin 2) × (K → ℝ) × (I → ℝ) =>
    ∫ η, A.weight g S p.1 p.2.1 p.2.2 η ∂LeeYang.prior I 2)
  apply continuousOn_univ.mp
  refine continuousOn_integral_of_compact_support (μ := LeeYang.prior I 2)
    (f := fun (p : (I → Spin 2) × (K → ℝ) × (I → ℝ)) η =>
      A.weight g S p.1 p.2.1 p.2.2 η) isCompact_univ ?_ ?_
  · exact ((A.joint_cont g S).comp (show Continuous
      (fun p : ((I → Spin 2) × (K → ℝ) × (I → ℝ)) × (I → Spin 2) =>
        (p.1.1,p.1.2.1,p.1.2.2,p.2)) by fun_prop)).continuousOn
  exact fun _ z _ hz => (hz (Set.mem_univ z)).elim

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
