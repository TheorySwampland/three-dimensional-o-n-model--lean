module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Reading

/-! Reassemble both tilted expectations with a single exterior probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer

open MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange continuous_exchange)
open Large.Plane (localRatio)
open Moderate (planar)
open Moderate.Coupling (Distinct shareWeight shareMean tilted)
open Moderate.Exchange (tableGain tableRatio)
open Split
open scoped unitInterval

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]

namespace Table

variable (P : Table N V E) {f g : (V → ℝ) → (V → ℝ) → ℝ}


variable {U : (V → ℝ) → ℝ}
theorem Z_second :
    P.Z = ∫ η, P.τ η * Real.exp (P.H η) ∂prior V N := by
  have hu := P.right_read (U := fun _ => 1) continuous_const
  simp only [mul_one] at hu
  rw [hu,Z]
  apply integral_congr_ae
  filter_upwards [Moment.ae_box P.axes] with η hd
  rw [(minus_weight P.u P.v P.ferro P.s _).const hd,mul_one]

theorem part_pos : 0 < partition P.H :=
  LeeYang.partition_pos (continuous_exchange _ _ _ _)

theorem expect_first (hc : Continuous U) :
    Exchange.expect P.H P.ρ (fun η => U (P.radius η)) =
      ∫ η, avg (P.total η) (P.positive (P.total η)) U ∂P.γ := by
  rw [P.integral_γ,Exchange.expect,LeeYang.mean,LeeYang.mean,
    div_div_div_cancel_right₀ P.part_pos.ne',P.left_read hc,P.Z_eq]

theorem expect_second (hc : Continuous U) :
    Exchange.expect P.H P.τ (fun η => U (P.radius η)) =
      ∫ η, avg (P.total η) (P.negative (P.total η)) U ∂P.γ := by
  rw [P.integral_γ,Exchange.expect,LeeYang.mean,LeeYang.mean,
    div_div_div_cancel_right₀ P.part_pos.ne',P.right_read hc,P.Z_second]

theorem of_conditional {W : (V → ℝ) → ℝ} {Y : (V → ℝ) → ℝ} {B : ℝ}
    (hU : Continuous U) (hW : Continuous W)
    (hY : Integrable (fun η => Y (P.total η)) P.γ)
    (hb : ∫ η, Y (P.total η) ∂P.γ ≤ B)
    (h : ∀ d, Box d → avg d (P.positive d) U ≤ avg d (P.negative d) W + Y d) :
    Exchange.expect P.H P.ρ (fun η => U (P.radius η)) ≤
      Exchange.expect P.H P.τ (fun η => W (P.radius η)) + B := by
  rw [P.expect_first hU,P.expect_second hW]
  have hi := P.int_avg (g := fun _ => U) P.positive_cont P.positive_pos (hU.comp continuous_snd)
  have hj := P.int_avg (g := fun _ => W) P.negative_cont P.negative_pos (hW.comp continuous_snd)
  apply (integral_mono_ae hi (hj.add hY) (P.ae_box.mono fun η hη => h _ hη)).trans
  rw [integral_add' hj hY]
  exact add_le_add le_rfl hb

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end
