module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Taylor.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.General
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Taylor

/-! The first-order expansion is uniform on the selected stages.
The remote factor cancels before either endpoint vector is bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test

open Collision Filter
open Return (Tail)
open Cloud (Stage)
open Collision.Ring (Stack factor)
open Collision.Projection (base main mainAt)
open Collision.Evolution (Budget BudgetAt)
open Collision.Probe (Taylor Difference expansion_at slot applyMap cancel_at Ratio ratio_power)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Γ : Ring.Gauge}

theorem taylor_at (U : Tail) {Q : BudgetAt ν z Γ}
    (hn : (U.val : Filter ℕ) ≤ Γ.net) (W : Peak.Windows) (k : ℕ)
    (hc : Γ.rate W.r ≤ Q.C) (hQ : 1 ≤ Q.T) {M : ℝ} (hM : 0 < M)
    {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R t : ℝ}, 10 ≤ R → Ratio Γ k H R → Q.M * |t| ≤ 1/16 →
      ∀ᶠ a in (stage U : Filter Stage), ∀ v w : ℝ × ℝ,
        Evolution.size v ≤ M → Evolution.size w ≤ M →
        Taylor W a.2 (mainAt ν z Γ (base W t) k R v w a)
          (mainAt ν z Γ Stack.empty k R v w a) t (C * t^2) := by
  obtain ⟨C,hC,he⟩ := expansion_at (Q := Q) W k hc hQ hH
  have hcoef := Projection.coefficient_pos k
  refine ⟨8 * Projection.coefficient k * M^2 * C, by positivity, ?_⟩
  intro R t hr hratio ht
  have hR : 0 < R := by linarith only [hr]
  have hstage : Tendsto Prod.snd (stage U : Filter Stage) Γ.net :=
    ((tendsto_snd.mono_left curry_le_prod).mono_left (stage_le U)).mono_right hn
  filter_upwards [hstage.eventually (he hr hratio ht),
    lift_difference_at U ν z Γ (base W t) Stack.empty k hR W] with a ha hl v w hv hw
  have hd : Difference W a.2 (mainAt ν z Γ (base W t) k R v w a)
      (mainAt ν z Γ Stack.empty k R v w a) t
      (Projection.coefficient k / Projection.unitAt Γ R k *
        (2 * Evolution.size v * (2 * Evolution.size w * (C * Projection.unitAt Γ R k * t^2)))) := by
    intro P N hp
    let L := slot P N
    let J := L + t • L.comp (applyMap W a.2)
    exact hl v w L J _ fun X Y hXY => ha hXY P N hp
  have hb := cancel_at hM hC hR Γ t k hv hw
  exact ⟨hd.taylor.1.trans hb,hd.taylor.2.trans hb⟩

theorem taylor (U : Tail) {Q : Budget ν z Δ} (W : Peak.Windows) (k : ℕ)
    (hc : factor Δ W.r ≤ Q.C) (hQ : 1 ≤ Q.T) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R t : ℝ}, 10 ≤ R → Q.M * |t| ≤ 1/16 →
      ∀ᶠ a in (stage U : Filter Stage), ∀ v w : ℝ × ℝ,
        Evolution.size v ≤ M → Evolution.size w ≤ M →
        Taylor W a.2 (main ν z Δ (base W t) k R v w a)
          (main ν z Δ Stack.empty k R v w a) t (C * t^2) := by
  obtain ⟨C,hC,he⟩ := taylor_at U (Q := Q.general) U.property W k hc hQ hM zero_lt_one
  exact ⟨C,hC,fun {R _} hr ht => he hr (ratio_power Δ k R) ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test
