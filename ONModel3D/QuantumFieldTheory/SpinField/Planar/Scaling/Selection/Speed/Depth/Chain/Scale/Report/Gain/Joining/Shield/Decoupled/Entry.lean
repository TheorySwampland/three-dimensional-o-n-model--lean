module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Two
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Series
import Mathlib.Tactic.Positivity

/-! Read the jets from a real representative only at order zero.
The unmarked value is specified for the actual empty diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty price_empty)
open UniqueCFT.Report (Law)
open Pairing (Two exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}

structure Decoupled (D : Record F W η θ B X) (T : Reading W)
    (c : ℝ) (μ : Measure Ω) (Q : Ω → I → Law Z) (g : (I → Z) → ℝ) : Prop where
  width : 0 < η.val
  positive : 0 < c
  scaled : D.Scaled T
  velocity : D.Velocity T
  bounds : ∀ w, Two F η c μ Q g (D.used w) (D.graph w)
    (Slot.price F η.val (D.graph w) * T η 0 w)
  initial : ∀ w, D.used w = 0 → D.graph w = empty →
    Slot.price F η.val (D.graph w) * T η 0 w =
      ∫ ω, (Law.array (Q ω)).mean g ∂μ

theorem Decoupled.estimate (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (x : N W) (hx : x ∈ grade D.used l)
    (hn : X.card ≤ n) (k : ℕ) :
    |N.eval W x (T θ k)| ≤
      2 * (q.mean g)^(exponent F η c) * (δ⁻¹)^l * ‖x‖ * coefficient (charge B δ η θ) n k := by
  have hp := q.mean_nonneg (fun i => (hg i).1)
  exact forward hq.positive hq.unit (by positivity) h.scaled h.velocity
    (fun w => (h.bounds w).bound hq hg h.width h.positive) x hx hn k

omit [IsProbabilityMeasure μ] in
theorem Decoupled.origin (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    {w : W} (hw : D.used w = 0) (he : D.graph w = empty) :
    N.eval W (vacuum θ w) (T θ 0) = q.mean g := by
  have ht := h.initial w hw he
  rw [h.scaled.scale η θ le_rfl D.room.le le_rfl,he,price_empty,hq.table] at ht
  rw [vacuum,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul]
  exact ht

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
