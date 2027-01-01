module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Report
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Terminal estimate on a full labelled diagram. Only the active
positions of the input seed are charged explicitly. The positions
created during differentiation are charged in the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}

variable {D : Record F W η θ B X} {T : Record.Reading W} {δ b : ℝ}

namespace Record

open UniqueCFT.Report (Law)
open Pairing (Realized exponent)
open Acceleration.Support (Fiber Carrier)
open Real (exp)

variable {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}

structure Test (D : Record F W η θ B X) (T : Reading W)
    (c : ℝ) (μ : Measure Ω) (Q : Ω → I → Law Z) (g : (I → Z) → ℝ) : Prop where
  width : 0 < η.val
  positive : 0 < c
  scaled : D.Scaled T
  velocity : D.Velocity T
  supports : ∀ w, ∃ u r : ℝ, u ≤ 2 ∧ Carrier F u r X (D.graph w)
  entry : ∀ w, Realized F η c μ Q g (D.used w) (fun _ : Fin 1 => D.graph w)
    (Slot.price F η.val (D.graph w) * T η 0 w)

theorem Test.estimate (h : D.Test T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (x : N W) (hx : x ∈ grade D.used l)
    (hn : X.card ≤ n) (k : ℕ) :
    |N.eval W x (T θ k)| ≤
      2 * (q.mean g)^(exponent F η c) * (δ⁻¹)^l * ‖x‖ * coefficient (charge B δ η θ) n k := by
  have hp := q.mean_nonneg (fun i => (hg i).1)
  refine forward hq.positive hq.unit (by positivity) h.scaled h.velocity ?_ x hx hn k
  intro w
  obtain ⟨u,r,hu,hw⟩ := h.supports w
  let z : Fiber F u r X := ⟨D.graph w,hw⟩
  have hr := h.entry w
  change Realized F η c μ Q g (D.used w) (fun _ : Fin 1 => z.val) _ at hr
  rw [← Pairing.family_eq z] at hr
  have hh := Pairing.realized_bound hq hg h.width h.positive hu
    (Pairing.identityLayout F u r X) (fun _ => z) hr
  rw [Pairing.single_price] at hh
  exact hh

theorem charge_nonneg (D : Record F W η θ B X) (hd : 0 < δ) :
    0 ≤ charge B δ η θ :=
  mul_nonneg (inv_nonneg.mpr hd.le) (mul_nonneg (by norm_num)
    (zero_le_one.trans (factor_one D.one (sub_pos.mpr D.room))))

theorem Test.terminal (h : D.Test T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (x : N W) (hx : x ∈ grade D.used l)
    (hn : X.card ≤ n) (hc : exp (2*charge B δ η θ*|t|) ≤ 3/2) {z : ℝ}
    (hs : HasSum (fun k => N.eval W x (T θ k) * t^k) z) :
    |z| ≤ 8 * ((δ⁻¹)^l * ‖x‖) * exp (2*charge B δ η θ*|t| *n) *
      (q.mean g)^(exponent F η c) := by
  have hp := q.mean_nonneg (fun i => (hg i).1)
  have hd := hq.positive
  refine (paid (charge_nonneg D hd) ?_ hc hs (h.estimate hq hg x hx hn)).trans_eq (by ring)
  positivity

end Record

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
