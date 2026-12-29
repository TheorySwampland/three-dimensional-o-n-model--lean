module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Increment
import Mathlib.Tactic.Positivity

/-! A short tube controls a unit tube by concavity, with a constant
uniform over the logarithmic scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse

def Small (S : Finset Sweep.Site → ℝ) (α : ℝ) : Prop :=
  ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ K ∧ ∀ {t v : ℝ}, 0 < v → v ≤ δ →
    Tube.arm S v t ≤ K*v^α*(1+|Real.log v|)

variable {S : Finset Sweep.Site → ℝ} {α M : ℝ}

theorem Small.unit (h : Small S α) (hs : StripEntropy S M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, Tube.arm S 1 t ≤ K := by
  obtain ⟨δ,C,hδ,hu,hC,hsmall⟩ := h
  refine ⟨C*δ^α*(1+|Real.log δ|)/δ,by positivity,fun t => ?_⟩
  have hz : Tube.arm S 0 t = 0 := by simp [Tube.arm]
  have hl := (Tube.arm_concave hs t).antitoneOn_slope_gt self_mem_Ici
    (show δ ∈ {u ∈ Ici (0:ℝ) | 0 < u} from ⟨hδ.le,hδ⟩)
    (show (1:ℝ) ∈ {u ∈ Ici (0:ℝ) | 0 < u} from ⟨zero_le_one,zero_lt_one⟩) hu
  simp only [slope_def_field,hz,sub_zero,div_one] at hl
  exact hl.trans (div_le_div_of_nonneg_right (hsmall hδ le_rfl) hδ.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
