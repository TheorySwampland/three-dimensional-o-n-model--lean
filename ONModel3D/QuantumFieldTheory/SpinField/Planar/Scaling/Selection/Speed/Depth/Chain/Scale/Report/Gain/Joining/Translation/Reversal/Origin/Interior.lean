module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.TableNorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Seed
import Mathlib.Tactic.NormNum

/-! The forward solution of the finite equation has a norm-convergent expansion at any strictly intermediate price. Its radius does not depend on the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B t z : ℝ} {α : ℂ}
    {D : Record F W η θ B X} {T : Reading W} {x : ℕ → N W}

variable {a b : Wide}

open Real (exp)

def finite (D : Record F W η θ B X) (f : Table.Map W) := D.evolution (D.seed f)

theorem closed_natural (h : D.closed) : D.Natural :=
  fun a b ha => h a b ha.le

theorem finite_equation (hd : D.closed) (f : Table.Map W)
    (ha : η.val < b.val) (hb : b.val < θ.val) :
    (D.tighten ha hb).Scaled (D.finite f) ∧
      (D.tighten ha hb).Velocity (D.finite f) :=
  D.generated ha hb (D.seed f) (closed_natural hd) (D.seed_matches f)

theorem finite_summable (hd : D.closed) (f : Table.Map W)
    (ha : η.val < a.val) (hm : a.val < b.val) (hb : b.val < θ.val)
    (ht : exp (2 * charge B 1 a b * |t|) ≤ 3/2) :
    Summable fun k => ‖t^k • D.finite f b k‖ := by
  obtain ⟨hs,hv⟩ := finite_equation hd f ha (hm.trans hb)
  exact forecast_summable (hs.portion le_rfl hm hb.le) (hv.portion le_rfl hm hb.le) ht

theorem forward_small (a b : Wide) (B : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), exp (2 * charge B 1 a b * |t|) ≤ 3/2 := by
  have h : Tendsto (fun t : ℝ => exp (2 * charge B 1 a b * |t|)) (𝓝 0) (𝓝 1) := by
    simpa only [abs_zero,mul_zero,Real.exp_zero] using
      ((continuous_abs.tendsto (0:ℝ)).const_mul (2 * charge B 1 a b)).rexp
  exact h.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 3/2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
