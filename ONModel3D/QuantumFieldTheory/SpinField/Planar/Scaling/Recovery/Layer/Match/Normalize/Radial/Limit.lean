module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Radial.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The square of the regularization parameter is the only
residual scale in the mean radial cost after imposing the same
fourth-power tolerance on the energy and the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial

open MeasureTheory Filter
open Draw (Stable variation)
open UniqueCFT.Report (Law)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
  {T : (I → ℝ) → Law A} {K t lo M ε a b : ℝ}
  {π : State} {X Y : Ω → Slot I J → ℝ}

def polynomial (K lo M t : ℝ) :=
  K^2 * ((t^2 / (lo/2)^3)^2 * (2*M + 2*(t^2)^2) + 32*t^2 / lo^2)

theorem identity (K M : ℝ) (hl : 0 < lo) (ht : 0 < t) :
    K^2 * rate t lo M ((t^2)^2) ((t^2)^2) = polynomial K lo M t := by
  unfold rate polynomial
  field_simp
  ring

theorem small (K M : ℝ) (hl : 0 < lo) (he : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      K^2 * rate t lo M ((t^2)^2) ((t^2)^2) ≤ ε := by
  have hc : Continuous (polynomial K lo M) := by unfold polynomial; fun_prop
  have hn : polynomial K lo M 0 < ε := by simpa [polynomial] using he
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.eventually (gt_mem_nhds hn))
  refine ⟨d/2,half_pos hd,fun t ht hb => ?_⟩
  rw [identity K M hl ht]
  exact le_of_lt (h (show t ∈ Metric.ball (0:ℝ) d by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact hb.trans_lt (half_lt_self hd)))

structure Slow (T : (I → ℝ) → Law A) (π : State) (Y : Ω → Slot I J → ℝ)
    (lo t ε : ℝ) : Prop where
  bound : ∃ f : Ω → ℝ, Continuous f ∧ (∫ σ, f σ ∂π.toMeasure) ≤ ε ∧
    ∀ a b : ℝ, lo ≤ a → lo ≤ b → ∀ σ,
      variation (table J t T (a • Y σ)) (table J t T (b • Y σ)) ^ 2 ≤ f σ * (a-b)^2

theorem slow (h : Stable T K) (hl : 0 < lo) (ht : 0 < t)
    (hh : K^2 * rate t lo M ((t^2)^2) ((t^2)^2) ≤ ε)
    (hx : Continuous X) (hy : Continuous Y)
    (hp : (∫ σ, power (X σ) ∂π.toMeasure) ≤ M)
    (hq : (∫ σ, (energy (X σ)-1)^2 ∂π.toMeasure) ≤ (t^2)^2)
    (hu : (∫ σ, ‖Y σ-X σ‖^2 ∂π.toMeasure) ≤ (t^2)^2) :
    Slow T π Y lo t ε :=
  ⟨_,continuous_price hx hy K t lo,(mean hx hy hp hq hu K t lo).trans hh,
    fun _ _ ha hb σ => point h hl ha hb ht (X σ) (Y σ)⟩

theorem Slow.square (h : Slow T π Y lo t ε) (ha : lo ≤ a) (hb : lo ≤ b) :
    (∫ σ, variation (table J t T (a • Y σ)) (table J t T (b • Y σ)) ^ 2 ∂π.toMeasure) ≤
      ε * (a-b)^2 := by
  obtain ⟨f,hf,he,hh⟩ := h.bound
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((hf.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _)
      (ae_of_all _ (hh a b ha hb))).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial
end
