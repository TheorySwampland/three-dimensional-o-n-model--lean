module

public import ONModel3D.StatisticalMechanics.Cylinder.Model.Continuous
public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Concentration
public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Orbital

/-! The trace of a stabilizer average can be integrated before or
after translating the group argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize

open MeasureTheory Restriction Model
open Character (haar)
open scoped ComplexConjugate

variable {N d : ℕ+} {R : Action N d}

def test (R : Action N d) (g : GroupO N) (h : H N) :=
  conj (LinearMap.trace ℂ _ (R (g * h.val)))

theorem continuous_test (hR : IsType R) (g : GroupO N) : Continuous (test R g) :=
  Complex.continuous_conj.comp ((Character.continuous_trace hR.2.1).comp
    (continuous_const.mul continuous_subtypeVal))

theorem K_one (R : Action N d) (g : GroupO N) (f : H N → ℂ) :
    K R g 1 f = ∫ h, test R g h * f h ∂haar (H N) := by
  simp only [K, test, mul_one]

theorem trace_average (hR : IsType R) (g : GroupO N) (n : ℕ) :
    LinearMap.trace ℂ _ (R g * Smoothing.average (Smoothing.kernel N n) R) =
      ∫ h : H N, (Smoothing.kernel N n h : ℂ) *
        LinearMap.trace ℂ _ (R (g * h.val)) ∂haar (H N) := by
  let A (h : H N) := (Smoothing.kernel N n h : ℂ) • Rotor.act R h.val
  have hc : Continuous A := (Complex.continuous_ofReal.comp
    (Smoothing.continuous_kernel N n)).smul ((Rotor.continuous_act hR).comp continuous_subtypeVal)
  have ha : Integrable A (haar (H N)) := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := (Rotor.read d).integral_comp_comm (ha.const_mul (Rotor.act R g))
  rw [Rotor.integral_left ha] at he
  refine he.symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  change Rotor.read d (Rotor.act R g * ((Smoothing.kernel N n h : ℂ) • Rotor.act R h.val)) = _
  have hm (S T : Rotor.Op d) (z : ℂ) : S * (z • T) = z • (S * T) := S.comp_smul z T
  rw [hm, map_smul, ← Rotor.act_mul]
  rfl

theorem test_average (hR : IsType R) (g : GroupO N) (n : ℕ) (h : H N) :
    conj (LinearMap.trace ℂ _ (R (g * h.val) * Smoothing.average (Smoothing.kernel N n) R)) =
      ∫ u : H N, (Smoothing.kernel N n u : ℂ) * test R g (h * u) ∂haar (H N) := by
  rw [trace_average hR, ← integral_conj]
  simp only [test, map_mul, Complex.conj_ofReal, Subgroup.coe_mul, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize
end
