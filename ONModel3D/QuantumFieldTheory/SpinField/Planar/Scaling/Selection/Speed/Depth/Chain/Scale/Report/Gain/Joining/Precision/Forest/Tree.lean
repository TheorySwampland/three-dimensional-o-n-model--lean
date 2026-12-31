module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Price
import Mathlib.Tactic.Positivity

/-! A chain is read from the same sample as its children.
The recursive bound on the children is used only when evaluating
the inside of that chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network Network.Diagram Network.Diagram.Forest
open Finset (univ mem_univ)
open Real (exp)
open scoped Classical

variable {s : Shape} {A B L C ρ ε : ℝ} {x : Data s}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Layout Volume.Space Ω}
    {K : ℝ} {X : Branch s → Ω → ℝ}

def region (A B L : ℝ) (x : Data s) (p : Option (Branch s)) :=
  ⋃ j ∈ children A B x univ p, room B L x j

def reading (A B : ℝ) (x : Data s) (X : Branch s → Ω → ℝ) (p : Option (Branch s)) :=
  ∏ j ∈ children A B x univ p, X j

structure Tree (P : Layout Volume.Space Ω) (μ : Measure Ω) (A B L C K ρ ε : ℝ)
    (x : Data s) (X : Branch s → Ω → ℝ) : Prop where
  valid : Valid A B x
  leg : ∀ i : Leg s, Bound P μ (room B L x (.inl i)) (X (.inl i)) C
  chain : ∀ i : Chain s,
    Bound P μ (region A B L x (some (.inr i))) (reading A B x X (some (.inr i)))
      (budget A B L C ρ ε x (.inr i)) →
    Run P μ (budget A B L C ρ ε x (.inr i)) K ρ (length (.inr i : Branch s))
      (room B L x (.inr i)) (X (.inr i))

structure Control (A B L C K ρ ε : ℝ) : Prop where
  outer : 1 < A
  ratio : A^2 < B
  radius : 1 ≤ L
  margin : 2*L ≤ A
  fixed : 0 ≤ K
  decay : 0 < ρ
  upper : ρ ≤ 1
  cost : fee K ρ ≤ C
  slack : 0 ≤ ε

theorem Control.one (h : Control A B L C K ρ ε) : 1 ≤ C :=
  (fee_one h.fixed h.decay h.upper).trans h.cost

theorem Tree.branch (t : Tree P μ A B L C K ρ ε x X) (h : Control A B L C K ρ ε)
    (i : Branch s) : Bound P μ (room B L x i) (X i) (price A B L C ρ ε x i) := by
  have hC := zero_le_one.trans h.one
  have hρ := h.decay.le
  induction i using WellFounded.induction
      (measure (fun j => (subtree A B x univ j).card)).wf with
  | h i ih =>
    rw [← price_eq t.valid h.outer h.ratio]
    cases i with
    | inl i =>
      refine (t.leg i).mono ?_
      rw [length,pow_zero,mul_one,budget,no_child_leg h.outer h.ratio,Finset.prod_empty,one_mul]
      exact le_mul_of_one_le_right hC (Real.one_le_exp (mul_nonneg h.slack (Volume.nonneg _ _ _)))
    | inr i =>
      let k : Branch s := .inr i
      have hc : Bound P μ (region A B L x (some k)) (reading A B x X (some k))
          (budget A B L C ρ ε x k) := by
        have hd := siblings t.valid h.outer h.ratio h.margin (some k)
        have hb := children_charge t.valid h.outer h.ratio h.radius h.margin k
        exact (Bound.prod (fun j hj => ih j (child_subtree_card_lt h.outer h.ratio hj)) hd).mono
          (prices hC hρ h.slack hb)
      exact ((t.chain i hc).bound hc.nonneg h.fixed h.decay h.upper).mono
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.cost (pow_nonneg hρ _))
          hc.nonneg)

theorem Tree.bound (t : Tree P μ A B L C K ρ ε x X) (h : Control A B L C K ρ ε)
    {v : ℝ} (hv : ∑ i ∈ roots A B x univ, charge A B L x i ≤ v) :
    Bound P μ (region A B L x none) (reading A B x X none)
      (C ^ endpoints s * ρ ^ marks s * exp (ε*v)) := by
  exact (Bound.prod (fun i _ => t.branch h i) (siblings t.valid h.outer h.ratio h.margin none)).mono
    (roots_price t.valid h.outer h.ratio (zero_le_one.trans h.one) h.decay.le h.slack hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
