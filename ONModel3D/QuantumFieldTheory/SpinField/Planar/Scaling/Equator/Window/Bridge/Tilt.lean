module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Hit

/-! Spin likelihood with arbitrary planar linear terms. The factor
independent of the unobserved spins is kept so that averaging over
the data recovers the original walk mass. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

structure Tilt (g : NonGaussian.Bridge.Graph I E) (S : Finset I) where
  weight : (I → ℝ) → (I → Spin 2) → ℝ
  field : I → ℂ
  scale : ℝ
  pos : 0 < scale
  joint : Continuous (fun u : (I → ℝ) × (I → Spin 2) => weight u.1 u.2)
  positive : ∀ q η, 0 < weight q η
  formula : ∀ q η, (scale : ℂ) * Complex.exp (Clone.action (mask g S).jump field (spin q η)) =
    weight (freeze S q) η

namespace Tilt

variable {g : NonGaussian.Bridge.Graph I E} {S : Finset I} (T : Tilt g S)

def mass (q : I → ℝ) := ∫ η, T.weight q η ∂LeeYang.prior I 2

def normal (q : I → ℝ) := T.mass (freeze S q) / T.scale

def coefficient (q : I → ℝ) := Clone.sum (mask g S).jump T.field (Clone.circle q)

def moment (F : (I → Spin 2) → ℝ) :=
  ∫ η, F η * T.weight 1 η ∂LeeYang.prior I 2

def covariance (i j : Fin 2) (a b : I) :=
  T.moment (fun η => coord i a η * coord j b η) -
    T.moment (coord i a) / T.mass 1 * T.moment (coord j b)

theorem weight_cont (q : I → ℝ) : Continuous (T.weight q) :=
  T.joint.comp (continuous_const.prodMk continuous_id)

theorem mass_cont : Continuous T.mass := by
  apply continuousOn_univ.mp
  refine continuousOn_integral_of_compact_support
    (f := fun q η => T.weight q η) isCompact_univ T.joint.continuousOn ?_
  exact fun _ z _ hz => (hz (Set.mem_univ z)).elim

theorem mass_pos (q : I → ℝ) : 0 < T.mass q := by
  refine (integral_pos_iff_support_of_nonneg (fun η => (T.positive q η).le)
    ((T.weight_cont q).integrable_of_hasCompactSupport (.of_compactSpace _))).mpr ?_
  rw [show Function.support (T.weight q) = Set.univ from
    Set.eq_univ_of_forall fun η => (T.positive q η).ne', measure_univ]
  exact zero_lt_one

theorem normal_cont : Continuous T.normal := by
  have hf : Continuous (freeze S) := by
    refine continuous_pi fun i => ?_
    by_cases h : i ∈ S
    · simp only [freeze,ite_eq_left h]
      exact continuous_const
    simp only [freeze,ite_eq_right h]
    exact continuous_apply _
  exact (T.mass_cont.comp hf).div_const _

theorem normal_pos (q : I → ℝ) : 0 < T.normal q :=
  div_pos (T.mass_pos _) T.pos

theorem normal_eq (q : I → ℝ) : T.scale * T.normal q = T.mass (freeze S q) :=
  mul_div_cancel₀ _ T.pos.ne'

theorem read {q : I → ℝ} (hq : 0 ≤ q) (p n : I → ℕ) :
    (T.scale : ℂ) * T.coefficient q p n =
      ∫ η, Clone.term q p n (XY.points I η) *
        (T.weight (freeze S q) η : ℂ) ∂LeeYang.prior I 2 := by
  rw [coefficient,Clone.integral_sum _ _ hq,
    ← (XY.points_preserving I).integral_comp (XY.points I).measurableEmbedding,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only
  rw [← T.formula q η,mul_left_comm]
  rfl

theorem represents : Path.Represents (mask g S) T.field T.normal := by
  intro q hq _
  apply mul_left_cancel₀ T.pos.ne'
  have he := T.read hq 0 0
  simp only [Clone.term_zero,one_mul,integral_complex_ofReal] at he
  rw [T.normal_eq]
  simpa only [coefficient,Clone.zero,mass,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] using congrArg Complex.re he

end Tilt

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
