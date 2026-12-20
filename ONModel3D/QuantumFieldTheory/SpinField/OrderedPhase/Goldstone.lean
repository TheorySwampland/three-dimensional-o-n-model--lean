module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.TransverseLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Equality
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Ordered
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Truncated

/-! The ordered-phase infrared limit with all spin dimensions and
all positive real scales. For one component the connected kernel is
summable by scalar-variance/finite.md (1)–(7) and scalar-phase/README.md
(20)–(24). The limiting transverse field is then zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter
open scoped Topology

open MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 1)}

theorem scalar_summable (hβ : 0 < β) (hν : IsErgodicGibbsState β ν)
    (hn : 0 < ‖magnetization ν‖) : Summable (truncated ν) := by
  have hl := Scalar.ergodic_length hβ hν
  rw [Scalar.truncated_eq_plus hβ.le hν.2.1 hl (Scalar.stationary_kernel hβ hν.2.1 hν.1)]
  apply Scalar.plus_summable hβ
  rw [← stationary_siteProbe (Scalar.plus_stationary hβ.le) 0,Scalar.plus_mean hβ.le]
  exact (hn.trans_eq hl).ne'

theorem scalar_second (hβ : 0 < β) (hν : IsErgodicGibbsState β ν)
    (hn : 0 < ‖magnetization ν‖) (f : SpinTest 1) :
    Tendsto (fun R : Scale =>
      ∫ σ, (fluctuation (magnetization ν) R σ f)^2 ∂ν.toMeasure) atTop (𝓝 0) :=
  tendsto_scalar_second hν.2.1 (scalar_summable hβ hν hn) f

theorem goldstone_limit (N : ℕ+) (β : ℝ) (hβ : 0 < β)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (hν : IsErgodicGibbsState β ν)
    (m : ℝ) (hm : 0 < m) (e : Spin N) (hmag : magnetization ν = m • e.val) :
    ∃ (α : ℝ) (μ : FieldLaw N) (F : Scale → SpinConfiguration N → Field N),
      0 < α ∧ m ^ 2 ≤ β * α ∧ β * α ≤ 1 ∧
      (∀ R, IsFluctuation (m • e.val) R (F R)) ∧
      HasFieldLimit atTop (fun R => ν.map (F R)) μ ∧ IsTransverseFreeField e α μ := by
  rcases (show 1 ≤ N.val from N.property).eq_or_lt with h | h
  · obtain rfl : N = 1 := PNat.eq h.symm
    have hn : 0 < ‖magnetization ν‖ := by
      rw [hmag,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_of_nonneg hm.le]
      exact hm
    exact goldstone_one_of_summable hβ hν hm hmag (scalar_summable hβ hν hn)
  · exact goldstone_limit_of_two_le N h β hβ ν hν m hm e hmag

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
