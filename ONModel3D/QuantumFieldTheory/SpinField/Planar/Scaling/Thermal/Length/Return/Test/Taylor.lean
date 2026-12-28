module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Taylor.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.General
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Taylor

/-! The first-order expansion is uniform on the selected stages.
The remote factor cancels before either endpoint vector is bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage stage_le)
open Cloud (Stage)
open Collision.Ring (Stack factor)
open Collision.Projection (base main mainAt)
open Collision.Probe (Taylor Difference slot applyMap cancel_at Ratio ratio_power)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge}

theorem taylor_at (U : Tail) {Q : BudgetAt ν z Γ}
    (hn : (U.val : Filter ℕ) ≤ Γ.net) (W : Peak.Windows) (k : ℕ)
    (hc : Γ.rate W.r ≤ Q.C) (hQ : 1 ≤ Q.T) {M : ℝ} (hM : 0 < M)
    {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R t : ℝ}, 10 ≤ R → Ratio Γ k H R → Q.M * |t| ≤ 1/16 →
      ∀ᶠ a in (stage U : Filter Stage), ∀ v w : ℝ × ℝ,
        Evolution.size v ≤ M → Evolution.size w ≤ M →
        Taylor W a.2 (mainAt (ν a.2) z Γ (base W t) k R v w a)
          (mainAt (ν a.2) z Γ Stack.empty k R v w a) t (C * t^2) := by
  obtain ⟨C,hC,he⟩ := expansion_at (Q := Q) W k hc hQ hH
  have hcoef := Projection.coefficient_pos k
  refine ⟨8 * Projection.coefficient k * M^2 * C, by positivity, ?_⟩
  intro R t hr hratio ht
  have hR : 0 < R := by linarith only [hr]
  have hstage : Tendsto Prod.snd (stage U : Filter Stage) Γ.net :=
    ((tendsto_snd.mono_left curry_le_prod).mono_left (stage_le U)).mono_right hn
  filter_upwards [hstage.eventually (he hr hratio ht),
    lift_difference_at U ν z Γ (base W t) Stack.empty k hR W] with a ha hl v w hv hw
  have hd : Difference W a.2 (mainAt (ν a.2) z Γ (base W t) k R v w a)
      (mainAt (ν a.2) z Γ Stack.empty k R v w a) t
      (Projection.coefficient k / Projection.unitAt Γ R k *
        (2 * Evolution.size v * (2 * Evolution.size w * (C * Projection.unitAt Γ R k * t^2)))) := by
    intro P N hp
    let L := slot P N
    let J := L + t • L.comp (applyMap W a.2)
    exact hl v w L J _ fun X Y hXY => ha hXY P N hp
  have hb := cancel_at hM hC hR Γ t k hv hw
  exact ⟨hd.taylor.1.trans hb,hd.taylor.2.trans hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
