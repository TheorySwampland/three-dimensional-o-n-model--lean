module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Route
import Mathlib.Tactic.Positivity

/-! Charge the endpoint constant and the costs of its own marks to each vertex before summing over children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open scoped Topology Classical
open Network.Eliminate (low)
variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    (h : Fits R T A B x)

open QFTInfra.Foundation (Point)
open Stress (position)
open Network.Mobius.Table (position_sub)
variable {O : Set (Point 2)} {p : Option (Chain s)}

open Network.Diagram.Forest (children subtree length)
variable {i j : Branch s} {a : Option (Branch s)}

variable {K D : ℝ}

def fee (A B : ℝ) (x : Data s) (K D : ℝ) (i : Branch s) :=
  ∏ j ∈ subtree A B x univ i, K * D^Forest.length j

theorem fee_nonneg (hK : 1 ≤ K) (hD : 1 ≤ D) (i : Branch s) :
    0 ≤ fee A B x K D i :=
  prod_nonneg fun _ _ => mul_nonneg (zero_le_one.trans hK)
    (pow_nonneg (zero_le_one.trans hD) _)

include h

theorem fee_step (K D : ℝ) (i : Branch s) :
    fee A B x K D i = K * D^Forest.length i *
      ∏ j ∈ kids A B x i, fee A B x K D j := by
  symm
  apply Additive.ofMul.injective
  simpa only [ofMul_mul,ofMul_prod,fee,kids] using
    Forest.sum_subtree h.valid h.outer h.finer (D := univ) (mem_univ i)
      (fun j => Additive.ofMul (K * D^Forest.length j))

theorem fee_leaf (K D : ℝ) (i : Leg s) :
    fee A B x K D (.inl i) = K := by
  rw [fee_step h,kids,Forest.no_child_leg h.outer h.finer,prod_empty,Forest.length,pow_zero,
    mul_one,mul_one]

theorem fee_root (K D : ℝ) :
    ∏ i ∈ roots A B x, fee A B x K D i = K^endpoints s * D^marks s := by
  have hh : ∏ i ∈ roots A B x, fee A B x K D i =
      ∏ j : Branch s, K * D^Forest.length j := by
    apply Additive.ofMul.injective
    simpa only [ofMul_prod,fee,roots] using
      Forest.sum_roots_subtree h.valid h.outer h.finer univ
        (fun j => Additive.ofMul (K * D^Forest.length j))
  rw [hh,prod_mul_distrib,prod_const,card_univ,Forest.card_branch,prod_pow_eq_pow_sum,
    Forest.sum_length]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
