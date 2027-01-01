module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Report
import Mathlib.Tactic.Positivity

/-! Increasing the gap allowance preserves each marked chain. The
original child estimate supplies the continuation at the smaller
allowance, independently of any graph reordering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open MeasureTheory Set
open Network Network.Diagram Network.Diagram.Forest
open Finset (univ)
open Precision.Forest (Bound Run Control Tree Layout budget factor factor_nonneg reading
  room region price prices siblings children_charge)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P : Layout Network.Volume.Space Ω}
    {U : Set Network.Volume.Space} {X : Ω → ℝ} {A B L C K ρ ε ε' d e : ℝ} {n : ℕ}

theorem widen_run (h : Run P μ d K ρ n U X)
    (hk : 0 ≤ K) (hr : 0 < ρ) (hd : d ≤ e) : Run P μ e K ρ n U X := by
  induction h with
  | children h => exact .children (h.mono hd)
  | mark _ step stop first gap ih =>
    exact .mark ih step (stop.trans (mul_le_mul_of_nonneg_left hd (by positivity))) first gap

theorem widen_control (h : Precision.Forest.Control A B L C K ρ ε) (he : ε ≤ ε') :
    Precision.Forest.Control A B L C K ρ ε' :=
  ⟨h.outer,h.ratio,h.radius,h.margin,h.fixed,h.decay,h.upper,h.cost,h.slack.trans he⟩

theorem widen_tree {s : Shape} {x : Data s} {Y : Branch s → Ω → ℝ}
    (h : Precision.Forest.Control A B L C K ρ ε) (he : ε ≤ ε') (ht : Tree P μ A B L C K ρ ε x Y) :
    Tree P μ A B L C K ρ ε' x Y := by
  refine ⟨ht.valid,ht.leg,?_⟩
  intro i _
  let k := (Sum.inr i : Branch s)
  have hC := zero_le_one.trans h.one
  have hy : Precision.Forest.Bound P μ (Precision.Forest.region A B L x (some k)) (reading A B x Y (some k))
      (Precision.Forest.budget A B L C ρ ε x k) :=
    (Precision.Forest.Bound.prod (fun j _ => ht.branch h j) (siblings ht.valid h.outer h.ratio h.margin (some k))).mono
      (Precision.Forest.prices hC h.decay.le h.slack (children_charge ht.valid h.outer h.ratio h.radius h.margin k))
  refine widen_run (ht.chain i hy) h.fixed h.decay ?_
  unfold Precision.Forest.budget
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right he (Network.Volume.nonneg _ _ _)))
    (Finset.prod_nonneg fun j _ => factor_nonneg hC h.decay.le j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
