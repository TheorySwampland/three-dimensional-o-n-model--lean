module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Average

/-! The connected point kernel at positive spacing. The inner and outer
windows can be at different radii. Both use the same spin row and the
same magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter MeasureTheory QFTInfra.Foundation
open Infrared (Dipole sample center dipoleCov)

/-- Center in the row itself before testing the second dipole. -/
def product (ν : State) (p : Pair × Pair) (σ : SpinConfiguration 2) : ℝ :=
  centered ν p.1 σ * realPair p.2 σ

def covariance (ν : State) (p q : Pair) : ℝ :=
  ∫ σ, product ν (p, q) σ ∂ν.toMeasure

def value (ν : State) (z : UnitFn) (a r s : Spacing) (u : Shape) : ℝ :=
  (z a).val ^ 4 * covariance ν (index (mesh a r) u.1) (index (mesh a s) u.2)

def density (H A : Dipole) (a r s : Spacing) (u : Shape) : ℝ :=
  test (mesh a r) H u.1 * test (mesh a s) A u.2

theorem product_le (ν : State) (p : Pair × Pair) (σ : SpinConfiguration 2) :
    |product ν p σ| ≤ 2 := by
  rw [product, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (realPair_le _ _)).trans (centered_le _ _ _)

theorem continuous_product (ν : State) (p : Pair × Pair) : Continuous (product ν p) :=
  ((continuous_realPair p.1).sub continuous_const).mul (continuous_realPair p.2)

private theorem measurable_paired (a b : Spacing) (f : Pair → Pair → ℝ) :
    Measurable (fun u : Shape => f (index a u.1) (index b u.2)) := by
  let p (u : Shape) := (index a u.1, index b u.2)
  have hp : Measurable p := ((measurable_index a).comp measurable_fst).prodMk
    ((measurable_index b).comp measurable_snd)
  exact (measurable_of_countable (Function.uncurry f)).comp hp

theorem measurable_value (ν : State) (z : UnitFn) (a r s : Spacing) :
    Measurable (value ν z a r s) :=
  measurable_paired (mesh a r) (mesh a s) (fun p q => (z a).val ^ 4 * covariance ν p q)

variable {S : LatticeFamily} {a r s : Spacing}

/-- Exact cell identity for the unnormalized dipole covariance. -/
theorem lattice (ν : State) (hS : IsRawField S) (z : UnitFn)
    (hr : (mesh a r).val ≤ 1) (hs : (mesh a s).val ≤ 1) (H A : Dipole) :
    dipoleCov (law ν S z a) (H.scale r.val) (A.scale s.val) =
      ∫ u, density H A a r s u * value ν z a r s u := by
  let p (u : Shape) := (index (mesh a r) u.1, index (mesh a s) u.2)
  have hp : Measurable p := ((measurable_index (mesh a r)).comp measurable_fst).prodMk
    ((measurable_index (mesh a s)).comp measurable_snd)
  have hf : Integrable (density H A a r s) :=
    (integrable_test hr H).mul_prod (integrable_test hs A)
  have he (σ : SpinConfiguration 2) :
      center ν (sample hS z a (H.scale r.val)) σ * sample hS z a (A.scale s.val) σ =
      (z a).val ^ 4 * ∫ u, density H A a r s u * product ν (p u) σ := by
    rw [center_eq ν hS z r hr, sample_eq hS z s hs, mul_mul_mul_comm,
      ← pow_add, ← integral_prod_mul]
    refine congrArg ((z a).val ^ 4 * ·) (integral_congr_ae (Eventually.of_forall fun u => ?_))
    exact mul_mul_mul_comm _ _ _ _
  rw [← Infrared.sample_pair ν hS z a]
  simp_rw [he]
  rw [integral_const_mul, swap ν hf hp (continuous_product ν) (product_le ν), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  exact mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
