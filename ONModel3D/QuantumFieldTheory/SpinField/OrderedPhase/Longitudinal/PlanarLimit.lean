module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BoxTest
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PlanarOrder
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.GaussianLimit

/-! The box argument for planar spins. It suffices to control the
long-wave cross covariance of each fixed pair in the aligned state.
The conclusion is for the original, arbitrary ordered ergodic state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β m : ℝ}

/-- The two sites stay fixed as the summation box tends to infinity. -/
def ProductZero (ν : ProbabilityMeasure (SpinConfiguration N)) (e : Spin N) : Prop :=
  ∀ u v : Site, ZeroCross ν.toMeasure
    ((readSpin e ∘ shift u) * (readSpin e ∘ shift v)) (readSpin e)

theorem ProductZero.box_zero {ν : ProbabilityMeasure (SpinConfiguration N)} {e : Spin N}
    (hp : ProductZero ν e) (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hr : IsReflectionPositiveState ν.toMeasure) (hm : 0 < m)
    (hmag : magnetization ν = m • e.val) :
    ZeroCross ν.toMeasure (readSpin e) (readSpin e) := by
  have hme : 0 < ⟪e.val,magnetization ν⟫_ℝ := by
    rw [hmag,inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one]
    exact hm
  exact zeroCross_of_window_products hr (continuous_readSpin e)
    (isLocalL2_readSpin ν e) (abs_readSpin_le e) hme (exists_window_fourth_bound he hβ e) hp

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {e : Spin 2}

theorem longitudinalZero_two_of_products (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hm : 0 < m) (hmag : magnetization ν = m • e.val)
    (hp : ProductZero (XY.plusState β) XY.axis) : LongitudinalZero ν e := by
  have hpos : 0 < spontaneousMagnetization 2 β := by
    refine lt_of_lt_of_le ?_ (norm_magnetization_le he.2.1 he.1)
    rwa [hmag,norm_smul,Real.norm_of_nonneg hm.le,norm_eq_of_mem_sphere,mul_one]
  have hz := hp.box_zero (XY.plus_ergodic hβ.le) hβ
    (reflectionPositive_planar_plus hβ.le) hpos (XY.plus_mean hβ.le)
  apply longitudinalZero_of_box (reflectionPositive_two hβ he)
    (covariance_two_nonneg hβ he hm hmag)
  exact Tendsto.congr (fun R => (windowCov_two_eq_plus hβ he hm hmag R).symm) hz

theorem goldstone_two_of_products (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hm : 0 < m) (hmag : magnetization ν = m • e.val)
    (hp : ProductZero (XY.plusState β) XY.axis) :
    ∃ (α : ℝ) (μ : FieldLaw 2) (F : Scale → SpinConfiguration 2 → Field 2),
      0 < α ∧ m^2 ≤ β*α ∧ β*α ≤ 1 ∧
      (∀ r, IsFluctuation (m • e.val) r (F r)) ∧
      HasFieldLimit atTop (fun r => ν.map (F r)) μ ∧ IsTransverseFreeField e α μ :=
  (goldstone_two_iff_longitudinal he hβ hm hmag).mpr
    (longitudinalZero_two_of_products he hβ hm hmag hp)

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
