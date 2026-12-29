module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Propagate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding.Unique
import Mathlib.Tactic.Ring

/-! The joint spectral density is determined by the translated real
window. Positive imaginary time recovers the delayed packets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open MeasureTheory Set Complex Margin
open Turn (Event origin)
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)

variable {σ : Measure EnergyPoint} [SigmaFinite σ] {g : EnergyPoint → ℂ} {f : Event → ℝ}

theorem unique (hσ : ∀ᵐ z ∂σ, |z.2 0| ≤ z.1) (hg : Integrable g σ)
    (hc : HasCompactSupport f)
    (h : ∀ a, tsupport (fun p => f (p-a)) ⊆ right → observe σ g a = 0) :
    g =ᵐ[σ] 0 := by
  have hn : ∀ᵐ z ∂σ, 0 ≤ z.1 := hσ.mono fun z hz => (abs_nonneg (z.2 0)).trans hz
  apply Embedding.packet_unique hn hg
  intro t ht y
  have hi := weighted hg (0,y)
  have hi' := edge_zero (positive_differentiableOn hi continuous_fst hn)
    (positive_continuousOn hi continuous_fst hn) isOpen_univ (convex_univ (𝕜 := ℝ)) univ_nonempty
  have hζ : 0 ≤ ((t : ℂ) * I).im := by simpa using ht
  refine Eq.trans ?_ (hi' ?_ hζ)
  · rw [positive]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [show I * (t * I * (z.1 : ℂ)) = -(t * (z.1 : ℂ)) by
      rw [← mul_assoc,← mul_assoc,mul_comm I (t:ℂ),mul_assoc (t:ℂ) I I,I_mul_I,mul_neg_one,neg_mul]]
    simp only [origin,zero_mul,zero_add,Boost.wave,packetEnergyFourierKernel,PiLp.inner_apply,
      Fin.sum_univ_two,Real.inner_apply,mul_assoc,← exp_add]
    rw [mul_comm (g z)]
    congr 2
    push_cast
    ring
  · intro s _
    rw [positive_real,← propagate hσ hg hc h (s,y),observe]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [origin,zero_mul,zero_add,mul_assoc,← Boost.wave_add]
    congr 2
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
