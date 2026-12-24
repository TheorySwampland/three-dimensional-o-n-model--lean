module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Separation.Basic

/-! Integral operators with a continuous complex kernel on a compact space.
These are the transfers of continuity/smooth-charge.md, lines 21–34, acting
on continuous functions with the square-integrable pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory
open scoped ComplexConjugate

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] (μ : Measure Y) [IsFiniteMeasure μ]

theorem integrable_of_continuous {Z E : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [NormedAddCommGroup E]
    [SecondCountableTopologyEither Z E] (ρ : Measure Z)
    [IsFiniteMeasure ρ] {f : Z → E} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The integral operator before continuity in the kernel is recorded. -/
def act (K : C(Y × Y, ℂ)) (g : C(Y, ℂ)) : C(Y, ℂ) :=
  ⟨fun x => ∫ y, K (x, y) * g y ∂μ, by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) (f := fun x y => K (x, y) * g y)
        (K.continuous.mul (g.continuous.comp continuous_snd)) isCompact_univ⟩

omit [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem continuous_section (K : C(Y × Y, ℂ)) (x : Y) : Continuous fun y => K (x, y) :=
  K.continuous.comp (Continuous.prodMk_right x)

theorem norm_act_le (K : C(Y × Y, ℂ)) (g : C(Y, ℂ)) :
    ‖act μ K g‖ ≤ μ.real Set.univ * ‖K‖ * ‖g‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  refine (norm_integral_le_of_norm_le_const (C := ‖K‖ * ‖g‖)
    (Filter.Eventually.of_forall fun y => ?_)).trans_eq (by ring)
  rw [norm_mul]
  exact mul_le_mul (K.norm_coe_le_norm _) (g.norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg _)

/-- The integral operator, continuous and linear in the kernel as well. -/
def op : C(Y × Y, ℂ) →L[ℂ] C(Y, ℂ) →L[ℂ] C(Y, ℂ) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ (act μ)
    (fun K L g => by
      ext x
      change (∫ y, (K (x, y) + L (x, y)) * g y ∂μ) = (∫ y, K (x, y) * g y ∂μ) + ∫ y, L (x, y) * g y ∂μ
      simp only [add_mul]
      exact integral_add
        (integrable_of_continuous μ ((continuous_section K x).mul g.continuous))
        (integrable_of_continuous μ ((continuous_section L x).mul g.continuous)))
    (fun c K g => by
      ext x
      change (∫ y, (c * K (x, y)) * g y ∂μ) = c * ∫ y, K (x, y) * g y ∂μ
      simp only [mul_assoc, integral_const_mul])
    (fun K f g => by
      ext x
      change (∫ y, K (x, y) * (f y + g y) ∂μ) = (∫ y, K (x, y) * f y ∂μ) + ∫ y, K (x, y) * g y ∂μ
      simp only [mul_add]
      exact integral_add
        (integrable_of_continuous μ ((continuous_section K x).mul f.continuous))
        (integrable_of_continuous μ ((continuous_section K x).mul g.continuous)))
    (fun c K g => by
      ext x
      change (∫ y, K (x, y) * (c * g y) ∂μ) = c * ∫ y, K (x, y) * g y ∂μ
      simp only [mul_left_comm _ c, integral_const_mul])) (μ.real Set.univ) (norm_act_le μ)

theorem op_apply (K : C(Y × Y, ℂ)) (g : C(Y, ℂ)) (x : Y) :
    op μ K g x = ∫ y, K (x, y) * g y ∂μ := rfl

/-- The square-integrable pairing, conjugate linear in the first variable. -/
def dot (f g : C(Y, ℂ)) : ℂ := ∫ y, conj (f y) * g y ∂μ

omit [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem continuous_dot (f g : C(Y, ℂ)) : Continuous fun y => conj (f y) * g y :=
  (Complex.continuous_conj.comp f.continuous).mul g.continuous

omit [R1Space Y] [SecondCountableTopology Y] in
theorem dot_add (f g h : C(Y, ℂ)) : dot μ f (g + h) = dot μ f g + dot μ f h := by
  simp only [dot, ContinuousMap.add_apply, mul_add]
  exact integral_add (integrable_of_continuous μ (continuous_dot f g))
    (integrable_of_continuous μ (continuous_dot f h))

omit [CompactSpace Y] [R1Space Y] [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure μ] in
theorem dot_smul (c : ℂ) (f g : C(Y, ℂ)) : dot μ f (c • g) = c * dot μ f g := by
  simp only [dot, ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

omit [CompactSpace Y] [R1Space Y] [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure μ] in
theorem dot_conj (f g : C(Y, ℂ)) : conj (dot μ f g) = dot μ g f := by
  rw [dot, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    simp only [map_mul, Complex.conj_conj, mul_comm])

omit [R1Space Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem norm_dot_le (f g : C(Y, ℂ)) : ‖dot μ f g‖ ≤ μ.real Set.univ * ‖f‖ * ‖g‖ := by
  refine (norm_integral_le_of_norm_le_const (C := ‖f‖ * ‖g‖)
    (Filter.Eventually.of_forall fun y => ?_)).trans_eq (by ring)
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg _)

/-- The pairing with a fixed function as a continuous linear functional. -/
def dotRight (f : C(Y, ℂ)) : C(Y, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous ⟨⟨dot μ f, dot_add μ f⟩, fun c g => dot_smul μ c f g⟩
    (μ.real Set.univ * ‖f‖) (norm_dot_le μ f)

omit [R1Space Y] [SecondCountableTopology Y] in
theorem dotRight_apply (f g : C(Y, ℂ)) : dotRight μ f g = dot μ f g := rfl

omit [R1Space Y] [SecondCountableTopology Y] in
theorem dot_add_left (f g h : C(Y, ℂ)) : dot μ (f + g) h = dot μ f h + dot μ g h := by
  rw [← dot_conj, dot_add, map_add, dot_conj, dot_conj]

omit [CompactSpace Y] [R1Space Y] [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure μ] in
theorem dot_smul_left (c : ℂ) (f g : C(Y, ℂ)) : dot μ (c • f) g = conj c * dot μ f g := by
  rw [← dot_conj, dot_smul, map_mul, dot_conj]

omit [CompactSpace Y] [R1Space Y] [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure μ] in
theorem dot_self (f : C(Y, ℂ)) : dot μ f f = ((∫ y, ‖f y‖^2 ∂μ : ℝ) : ℂ) := by
  rw [dot, ← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    dsimp only
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq])

/-- Hermitian kernels. -/
def Hermitian (K : C(Y × Y, ℂ)) : Prop := ∀ x y, K (y, x) = conj (K (x, y))

variable {μ}

theorem dot_op (K : C(Y × Y, ℂ)) (f g : C(Y, ℂ)) :
    dot μ f (op μ K g) = ∫ x, ∫ y, conj (f x) * K (x, y) * g y ∂μ ∂μ := by
  simp only [dot, op_apply, ← integral_const_mul, mul_assoc]

theorem Hermitian.dot_op_left {K : C(Y × Y, ℂ)} (hK : Hermitian K) (f g : C(Y, ℂ)) :
    dot μ f (op μ K g) = dot μ (op μ K f) g := by
  rw [← dot_conj μ g (op μ K f), dot_op, dot_op, ← integral_conj]
  have hc : Continuous fun p : Y × Y => conj (f p.1) * K (p.1, p.2) * g p.2 :=
    ((Complex.continuous_conj.comp (f.continuous.comp continuous_fst)).mul K.continuous).mul
      (g.continuous.comp continuous_snd)
  rw [integral_integral_swap (f := fun x y => conj (f x) * K (x, y) * g y)
    (integrable_of_continuous (μ.prod μ) hc)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [map_mul, Complex.conj_conj, hK y x]
  ring

/-- The value of the operator is the pairing with a column of the kernel. -/
def column (K : C(Y × Y, ℂ)) (y : Y) : C(Y, ℂ) :=
  ⟨fun x => K (x, y), K.continuous.comp (Continuous.prodMk_left y)⟩

theorem Hermitian.op_eq_dot {K : C(Y × Y, ℂ)} (hK : Hermitian K) (g : C(Y, ℂ)) (y : Y) :
    op μ K g y = dot μ (column K y) g := by
  rw [op_apply, dot]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    change K (y, x) * g x = conj (K (x, y)) * g x
    rw [hK x y])

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
