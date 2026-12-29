module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Local
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-! Joint spectral symbols of the shifted spatial approximate identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Filter Set MeasureTheory Complex Margin
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open Turn (Event origin)
open scoped ContDiff InnerProductSpace ComplexConjugate

def symbol (n : ℕ) (p : Event) (z : EnergyPoint) :=
  Boost.wave (origin p z) * spatialFactor n z

theorem smooth (n : ℕ) (y : Plane) : ContDiff ℝ ∞ (bump n y) :=
  (spatialWindow_smooth n).comp (contDiff_id.sub contDiff_const)

theorem compact (n : ℕ) (y : Plane) : HasCompactSupport (bump n y) :=
  (spatialWindow_compact n).comp_homeomorph (Homeomorph.subRight y)

theorem symbol_zero (n : ℕ) (z : EnergyPoint) : symbol n (0,0) z = spatialFactor n z := by
  simp [symbol,origin,Boost.wave]

theorem continuous_spatial (n : ℕ) : Continuous (spatialFactor n) := by
  unfold spatialFactor
  have hi : Integrable (spatialWindow n) :=
    (spatialWindow_smooth n).continuous.integrable_of_hasCompactSupport (spatialWindow_compact n)
  refine continuous_of_dominated ?_ ?_ hi.norm ?_
  · intro z
    apply Continuous.aestronglyMeasurable
    exact (spatialWindow_smooth n).continuous.smul (by unfold packetEnergyFourierKernel; fun_prop)
  · intro z
    exact .of_forall fun y => by
      rw [norm_smul,NonGaussian.Harmonic.Spectrum.kernel_norm,zero_mul,neg_zero,
        Real.exp_zero,mul_one]
  · refine .of_forall fun y => ?_
    unfold packetEnergyFourierKernel
    fun_prop

theorem symbol_space (n : ℕ) (y : Plane) (z : EnergyPoint) :
    (∫ x, (bump n y x : ℂ) * Boost.wave (origin (0,x) z)) = symbol n (0,y) z := by
  rw [← integral_add_right_eq_self _ y,symbol,spatialFactor,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he : origin (0,x+y) z = origin (0,y) z + origin (0,x) z := by
    simp only [origin,PiLp.add_apply]
    ring
  have hk : Boost.wave (origin (0,x) z) = packetEnergyFourierKernel 0 x z := by
    simp only [origin,Boost.wave,packetEnergyFourierKernel,zero_mul,neg_zero,ofReal_zero,zero_add,
      PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
    congr 1
    push_cast
    ring
  simp only [bump,add_sub_cancel_right,he,Boost.wave_add,hk,Complex.real_smul]
  ring

theorem symbol_times (n m : ℕ) (p q : Event) (z : EnergyPoint) :
    conj (symbol n (0,p.2) z) * symbol m (0,q.2) z * Boost.wave ((q.1-p.1)*z.1) =
      conj (symbol n p z) * symbol m q z := by
  have hs (k : ℕ) (a : Event) : symbol k a z =
      Boost.wave (a.1*z.1) * symbol k (0,a.2) z := by
    rw [symbol,symbol,← mul_assoc,← Boost.wave_add]
    simp only [origin,zero_mul,zero_add,add_assoc]
  have he : Boost.wave ((q.1-p.1)*z.1) =
      conj (Boost.wave (p.1*z.1)) * Boost.wave (q.1*z.1) := by
    simp only [Boost.wave,← exp_conj,map_mul,conj_I,conj_ofReal,← exp_add]
    congr 1
    push_cast
    ring
  rw [hs n p,hs m q,map_mul,he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
end
