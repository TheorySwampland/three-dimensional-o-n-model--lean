module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Cross
import NonzeroQFT.RegularityPropagation

/-! The nonnegative energy in a joint packet yields a bounded extension
to the right half-plane, jointly continuous in complex time and real
transverse displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open MeasureTheory
open Critical.Rotation (Slice rightPlane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (SpaceTimeHankelPositive packetEnergyFourier packetEnergyFourierKernel
    differentiableOn_integral_of_bounded_holomorphic)

local notation "P" => EuclideanSpace ℝ (Fin 2)

variable {K : ℝ → P → ℂ}

theorem slice_of_packet_on (hp : SpaceTimeHankelPositive K)
    (hc : ContinuousOn (Function.uncurry K) {p | 0 ≤ p.1})
    (hb : ∃ B : ℝ, ∀ t, 0 ≤ t → ∀ y, ‖K t y‖ ≤ B) :
    Nonempty (Slice rightPlane (fun u v => K u (EuclideanSpace.single 0 v))) := by
  obtain ⟨ρ,hρ,hK⟩ := exists_joint_spectrum_on hp hc hb
  -- Taking the positive part only changes the kernel on a null set.
  let H (z : ℂ) (v : ℝ) (q : ℝ × P) :=
    Complex.exp (-(z * ↑(max q.1 0)) + Complex.I * ↑(v * q.2 0))
  have hm (z : ℂ) (v : ℝ) : Continuous (H z v) := by
    unfold H
    fun_prop
  have hsize (z : ℂ) (hz : z ∈ rightPlane) (v : ℝ) (q : ℝ × P) : ‖H z v q‖ ≤ 1 := by
    change 0 < z.re at hz
    simp only [H,Complex.norm_exp,Real.exp_le_one_iff,Complex.add_re,Complex.neg_re,
      Complex.I_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,zero_mul,add_zero]
    exact neg_nonpos.mpr (mul_nonneg hz.le (le_max_right _ _))
  refine ⟨fun z v => ∫ q, H z v q ∂ρ.toMeasure,ρ.toMeasure.real Set.univ,
    measureReal_nonneg,?_,?_,?_,?_⟩
  · apply continuousOn_of_dominated (s := rightPlane ×ˢ (Set.univ : Set ℝ))
      (F := fun p : ℂ × ℝ => H p.1 p.2) (bound := fun _ => 1)
      (fun p _ => (hm p.1 p.2).aestronglyMeasurable)
      (fun p hp => ae_of_all _ (hsize p.1 hp.1 p.2)) (integrable_const _)
    refine ae_of_all _ fun q => Continuous.continuousOn ?_
    unfold H
    fun_prop
  · intro v
    have ho : IsOpen rightPlane := isOpen_lt continuous_const Complex.continuous_re
    refine differentiableOn_integral_of_bounded_holomorphic (H := fun z => H z v) ho ?_
      (fun z _ => (hm z v).aestronglyMeasurable) (fun z hz => hsize z hz v)
    intro q
    unfold H
    fun_prop
  · intro z hz v
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ (hsize z hz v))).trans_eq (one_mul _)
  · intro u hu v
    change 0 < u at hu
    rw [← hK u hu.le,packetEnergyFourier]
    apply integral_congr_ae
    filter_upwards [hρ] with q hq
    simp only [packetEnergyFourierKernel,H,max_eq_left hq,EuclideanSpace.inner_single_right,
      starRingEnd_apply,star_trivial,Complex.ofReal_neg,Complex.ofReal_mul]

theorem slice_of_packet (hp : SpaceTimeHankelPositive K)
    (hc : Continuous (Function.uncurry K))
    (hb : ∃ B : ℝ, ∀ t, 0 ≤ t → ∀ y, ‖K t y‖ ≤ B) :
    Nonempty (Slice rightPlane (fun u v => K u (EuclideanSpace.single 0 v))) :=
  slice_of_packet_on hp hc.continuousOn hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
