module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Bit
import Mathlib.Tactic.Ring

/-! The first-order term cancels under the fair two-bit law.
The remaining quadratic coefficient and the remainder vary
continuously with the entire family of replica spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Filter Finset StatisticalMechanics
open Magnetic Magnetic.Joint
open scoped ENNReal Topology

variable {k : ℕ}

def response (v : Fin k → Channel.Vector) (t : ℝ) : ℝ :=
  ∫ y, ∏ i, (1 + t * linear y (v i)) ∂fair

theorem average_expansion :
    ∃ F : (Fin k → Channel.Vector) × ℝ → ℝ, Continuous F ∧
      ∀ v t, response v t = 1 + t^2 * (second v + t * F (v,t)) := by
  obtain ⟨R,hR,he⟩ := expansion (univ : Finset (Fin k))
  let w (y : Relay.Bit) (v : Fin k → Channel.Vector) : Fin k → ℝ := fun i => linear y (v i)
  let F (p : (Fin k → Channel.Vector) × ℝ) := (∑ y, R (w y p.1,p.2)) / 4
  have hw (y : Relay.Bit) : Continuous (w y) := by
    unfold w linear
    fun_prop
  have hf : Continuous F := by
    unfold F
    exact (continuous_finsetSum _ fun y _ =>
      hR.comp (((hw y).comp continuous_fst).prodMk continuous_snd)).div_const _
  refine ⟨F,hf,fun v t => ?_⟩
  have hl : (∑ y, ∑ i, w y v i) = 0 := by
    unfold w
    simp only [linear_total,linear_sum]
  have hq : (∑ y, quadratic univ (w y v)) = 4 * second v := quadratic_sum v
  rw [response, integral_fair]
  change (∑ y, ∏ i, (1 + t * w y v i)) / 4 = _
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,hl,hq]
  have h1 : (∑ _ : Relay.Bit, (1 : ℝ)) = 4 := by rw [Relay.sum_bit]; norm_num
  rw [h1]
  unfold F
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
end
