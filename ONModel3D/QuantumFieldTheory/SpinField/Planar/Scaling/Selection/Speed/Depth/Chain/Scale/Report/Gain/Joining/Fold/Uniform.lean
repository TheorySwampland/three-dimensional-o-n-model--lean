module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Charges
import Mathlib.Tactic.Positivity

/-! The radius and norm bound for the compensating sums work at
all period counts, in particular for the growing truncation windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network Finset
open Chart.Phase (along geometric)
open scoped Topology Ring

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {θ : ℝ} {L : B}

variable [CompleteSpace B]

theorem charges_one (hθ : |θ| * ‖(1:B)‖ < 1) :
    AnalyticAt ℝ (charges θ) (1:B) :=
  charges_analytic hθ (by rw [Ring.inverse_one]; exact hθ) isUnit_one

theorem charges_near (hθ : |θ| * ‖(1:B)‖ < 1) :
    ∀ᶠ L in 𝓝 (1:B), IsUnit L ∧
      ∀ n : ℤ, chargeAt n (charges θ L) = θ^n.natAbs • geometric L n := by
  have ha : AnalyticAt ℝ Ring.inverse (1:B) := analyticAt_inverse 1
  have h : |θ| * ‖(1:B)⁻¹ʳ‖ < 1 := by rw [Ring.inverse_one]; exact hθ
  have hp : ∀ᶠ L in 𝓝 (1:B), |θ| * ‖L‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds hθ)
  have hm : ∀ᶠ L in 𝓝 (1:B), |θ| * ‖L⁻¹ʳ‖ < 1 :=
    (continuousAt_const.mul ha.continuousAt.norm).eventually (gt_mem_nhds h)
  have hu : ∀ᶠ L in 𝓝 (1:B), IsUnit L := Units.isOpen.mem_nhds isUnit_one
  filter_upwards [hu,hp,hm] with L hL hp' hm'
  exact ⟨hL,charges_apply hθ hp' hm' hL⟩

theorem geometric_bound (hθ : |θ| * ‖(1:B)‖ < 1) :
    ∃ C > (0:ℝ), ∀ᶠ L in 𝓝 (1:B), ∀ n : ℤ,
      ‖θ^n.natAbs • geometric L n‖ ≤ C := by
  refine ⟨‖charges θ (1:B)‖ + 1,by positivity,?_⟩
  filter_upwards [charges_near hθ,(charges_one hθ).continuousAt.norm.eventually_le_const
    (lt_add_one _)] with L h hb
  intro n
  rw [← h.2]
  exact (chargeAt_bound _ _).trans hb


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
