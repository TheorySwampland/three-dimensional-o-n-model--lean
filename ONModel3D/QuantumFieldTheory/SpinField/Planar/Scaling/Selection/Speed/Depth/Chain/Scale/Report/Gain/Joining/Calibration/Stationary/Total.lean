module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Branch
import Mathlib.Tactic.Linarith

/-! The attracting branch has the empty graph as total on a whole
neighborhood of the base point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary

open Network Network.Flow Finset Filter
open Recovery.Letter.Restart.Symmetry (Group3 Signed)
open Letter.Period.Magnetic.Report Letter.Period.Magnetic.Initial
open Network.Flow.Slot (Mass)
open scoped Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u Δ σ : ℝ}
    {m : ℕ} {η : Wide} {S : Step F u Δ σ m A Θ} {ρ : Group3 →* Equiv.Perm A}
    {Y : A → Mass F u} {U : Table.Map F.Tone → A → Mass F u}

theorem project_total (ρ : Group3 →* Equiv.Perm A) (hy : ∑ a, Y a = vacuum F u η) :
    ∑ a, Orbit.project ρ Y a = vacuum F u η := by
  have he (s : Signed (Fin 2)) : ∑ a, Orbit.action ρ s Y a = vacuum F u η := by
    simp only [Orbit.action_apply,← map_sum]
    rw [Equiv.sum_comp (ρ (1,s)) Y,hy,Orbit.vacuum]
  rw [Orbit.project_apply]
  simp only [Pi.smul_apply,Finset.sum_apply,← smul_sum]
  rw [sum_comm]
  simp_rw [he]
  exact Orbit.mean _

theorem total (h : S.Branch (Orbit.project ρ) Y U) :
    ∀ᶠ x in 𝓝 S.op.base, (∑ a, U x a = vacuum F u S.η) ∧ Orbit.project ρ (U x) = U x := by
  filter_upwards [h.2.1] with x hx
  exact ⟨by rw [← hx]; exact project_total ρ (S.update_total x (U x)),
    by rw [← hx]; exact Orbit.idempotent _ _⟩

theorem lipschitz {P : (A → Mass F u) →L[ℝ] (A → Mass F u)} (h : S.Branch P Y U) :
    ∃ K > (0:ℝ), ∃ V ∈ 𝓝 S.op.base, ∀ x ∈ V, ∀ y ∈ V, ‖U x - U y‖ ≤ K * ‖x-y‖ := by
  let T := fderiv ℝ U S.op.base
  obtain ⟨V,hV,hv⟩ := h.1.hasStrictFDerivAt.approximates_deriv_on_nhds (c := 1) (.inr one_pos)
  refine ⟨‖T‖+1,add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos,V,hV,fun x hx y hy => ?_⟩
  have he : ‖U x - U y - T (x-y)‖ ≤ 1 * ‖x-y‖ := hv x hx y hy
  rw [add_mul]
  linarith only [he,T.le_opNorm (x-y),norm_sub_norm_le (U x - U y) (T (x-y))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary
end
