module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Circle
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Power
import ONModel3D.StatisticalMechanics.PhaseDiagram.ZeroMagnetization
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.CorrelationDecay
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CommonReflection

/-! Decay of the two-point function without field at zero spontaneous
magnetization, uniform-phase-diagram/ordering/circle.md, line 49. The constant
does not depend on the temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature

open MeasureTheory Filter PhaseDiagram Response
open scoped Topology InnerProductSpace
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState)
open QuantumFieldTheory.SpinField.OrderedPhase (Spectral.corr Spectral.abs_corr_decay)

variable {N : ℕ+} {β : ℝ}

theorem abs_twoPoint_le (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (x : Site) :
    |spinTwoPoint (isotropicState N β) x| ≤ 375 / (1 + dist x 0) := by
  let ν := isotropicState N β
  obtain ⟨hu, hp⟩ := zeroPhase_all N β hβ hz
  have hr := QuantumFieldTheory.SpinField.Critical.reflectionPositive_of_isotropic hu hβ.le hp
  have hc (k : Fin N) (y : Site) : Continuous fun σ : SpinConfiguration N => (σ y).val k :=
    (EuclideanSpace.proj k).continuous.comp (continuous_spin N y)
  let A (k : Fin N) : C(Spin N, ℝ) :=
    ⟨fun s => s.val k, (EuclideanSpace.proj k).continuous.comp continuous_subtypeVal⟩
  have hm : magnetization ν = 0 :=
    magnetization_eq_zero_of_neg ((isotropicState_spec N β).2.2 _)
  have hs (y : Site) : spinTwoPoint ν y = ∑ k, Spectral.corr ν (A k) y := by
    simp only [Spectral.corr]
    have hi (k : Fin N) : Integrable (fun σ => A k (σ 0) * A k (σ y)) ν.toMeasure :=
      ((hc k 0).mul (hc k y)).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun σ => ?_))
      (integral_finsetSum _ fun k _ => hi k)
    simp only [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    change inner ℝ ((σ 0).val k) ((σ y).val k) = (σ 0).val k * (σ y).val k
    simp [mul_comm]
  have hd (k : Fin N) : |Spectral.corr ν (A k) x| ≤
      375 / (1 + dist x 0) * Spectral.corr ν (A k) 0 := by
    refine Spectral.abs_corr_decay hr (A k) ?_ x
    have := congrArg (fun v : SpinSpace N => v k) hm
    rw [magnetization_apply] at this
    exact this
  rw [hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hd k).trans ?_)
  rw [← Finset.mul_sum, ← hs, spinTwoPoint_zero, mul_one]

theorem twoPoint_fieldState {T : Type} [AddCommGroup T] [Fintype T] (p : Site →+ T) (e : Fin N)
    (h : ℝ) (x : Site) : spinTwoPoint (fieldState β p e h) x = two β p e h (p x) := by
  rw [spinTwoPoint, fieldState, integral_periodLaw p _ (continuous_spin_inner N 0 x),
    integral_fieldLaw_eq_mean]
  simp [extendPeriod, two]

/-- The decay on dyadic tori of growing side, along the first axis. -/
theorem eventually_two_le (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (e : Fin N)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, two β (dyadicProjection k) e 0 (dyadicProjection k (n • Pi.single 0 1)) ≤
      375 / (1 + n) + δ := by
  let x : Site := n • Pi.single 0 1
  have hl := tendsto_isotropic (e := e) (p := dyadicProjection) (h := fun _ => 0) hβ hz
    (tendsto_const_nhds (f := atTop)) eventually_dyadic_injOn
  have h1 := ((continuous_spinTwoPoint N x).tendsto _).comp hl
  have hx : dist x 0 = n := by
    have hv : x = Pi.single 0 (n:ℤ) := by
      simp only [x, ← Pi.single_smul, nsmul_eq_mul, mul_one]
    rw [hv, dist_zero_right, Pi.norm_single, Int.norm_natCast]
  have h2 : spinTwoPoint (isotropicState N β) x < 375 / (1 + n) + δ := by
    have := (abs_le.mp (abs_twoPoint_le hβ hz x)).2
    rw [hx] at this
    linarith
  filter_upwards [h1.eventually_lt_const h2] with k hk
  simp only [Function.comp_apply, twoPoint_fieldState] at hk
  exact hk.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature
end
