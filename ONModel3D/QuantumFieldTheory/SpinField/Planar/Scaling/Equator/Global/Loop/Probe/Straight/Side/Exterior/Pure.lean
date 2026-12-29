module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Exterior.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Exterior.Product
public import UniqueCFT.Entropy.Mutual.ExteriorPure
import Mathlib.Tactic.Linarith

/-! Absolute mixing of finite patterns implies purity and vanishing exterior information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy
open UniqueCFT.Entropy renaming Pattern → Row, weight → bitMass
open Plane (Bit block data)
open Plane.Bit (Pair value mass index)

namespace Exterior

variable {μ : ProbabilityMeasure (Bit → Bool)} {s t u : Finset Bit} {i : Bit} {d : ℝ}
open scoped ComplexOrder

def Decouples (μ : ProbabilityMeasure (Bit → Bool)) : Prop :=
  ∀ (s : Finset Bit) (x : Row s) (ε : ℝ), 0 < ε →
    ∃ u : Finset Bit, s ⊆ u ∧ ∀ t, Disjoint t u → drift μ x t ≤ ε

variable {F G : PositiveNet Bit}

private theorem bound_prediction (h : Decomposition μ F G) (t : Finset Bit) (x : Row s) :
    prediction μ F t x ≤ F.mass * bitMass μ x + drift μ x t := by
  rw [prediction, ← F.sum_diag t, Finset.sum_mul, drift, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  let p := F.diag z / bitMass μ z
  have hn := UniqueCFT.Entropy.weight_nonneg μ z
  have hp : 0 ≤ p := div_nonneg (F.diag_nonneg z) hn
  have hu : p ≤ 1 := div_le_one_of_le₀ (h.diag_le z) hn
  have he : p * bitMass μ z = F.diag z := by
    rcases hn.eq_or_lt with hz | hz
    · rw [← hz, mul_zero]
      exact (le_antisymm ((h.diag_le z).trans_eq hz.symm) (F.diag_nonneg z)).symm
    exact div_mul_cancel₀ _ hz.ne'
  have hq := (mul_le_mul_of_nonneg_right
    (le_abs_self (jointWeight μ x z - bitMass μ x * bitMass μ z)) hp).trans
      (mul_le_of_le_one_right (abs_nonneg _) hu)
  change jointWeight μ x z * p ≤ _
  linarith only [hq, congrArg (fun a => a * bitMass μ x) he]

private theorem diag_upper (hm : Decouples μ) (h : Decomposition μ F G) (x : Row s) :
    F.diag x ≤ F.mass * bitMass μ x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, hu, hh⟩ := hm s x ε hε
  exact le_of_tendsto (h.tendsto_prediction_of_subset hu x) (.of_forall fun v =>
    (bound_prediction h (v \ u) x).trans (add_le_add le_rfl (hh _ disjoint_sdiff_self_left)))

private theorem diag_eq (hm : Decouples μ) (h : Decomposition μ F G) (x : Row s) :
    F.diag x = F.mass * bitMass μ x := by
  refine le_antisymm (diag_upper hm h x) ?_
  linarith only [diag_upper hm h.swap x, h.diag_add x,
    congrArg (fun c => c * bitMass μ x) h.mass_add]

theorem Decouples.pure (hm : Decouples μ) : PureState μ := by
  intro F G h
  refine ⟨F.mass, F.mass_nonneg, h.mass_le, fun s x y => ?_⟩
  have hf := F.norm_le_localState F.mass_nonneg (fun _ => diag_eq hm h _) x y
  have hg := G.norm_le_localState G.mass_nonneg (fun _ => diag_eq hm h.swap _) x y
  have hl : F.mass * localState μ s x y ≤ (F.density s x y).re := by
    linarith only [(Complex.re_le_norm _).trans hg, h.re_add x y,
      congrArg (fun c => c * localState μ s x y) h.mass_add]
  have he := le_antisymm (Complex.re_le_norm _) (hf.trans hl)
  exact Complex.ext (le_antisymm (he.le.trans hf) hl)
    (Complex.nonneg_iff.mp (Complex.re_eq_norm.mp he)).2.symm

theorem Decouples.decay (hm : Decouples μ) : ExteriorDecay (regionEntropy μ) := by
  have hb : Mutual.Remote.BufferBound atTop (fun _ : Finset Bit => μ) id := by
    intro a
    refine ⟨(Fintype.card (Row a) : ℝ)^2, .of_forall fun _ => .of_forall fun _ => ?_⟩
    exact product_bound (Mutual.finiteJoint_posSemidef _ _ _) (Mutual.trace_finiteJoint _ _ _)
  exact hb.decay hm.pure tendsto_id (fun _ x y => tendsto_reduction_apply μ x y)
    (tendsto_finiteEntropy μ)

end Exterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
