module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Panel
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Small supports and repeated labels in a deterministic moment majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open Finset

variable {K I : Type} [Fintype K] [DecidableEq I]

/-- An arbitrary set of labels can refer to the same site. -/
def Twice (x : K → I) : Prop := ∀ a, #{k | x k = a} ≤ 2

theorem sum_twice {x : K → I} {V : Finset I} (hx : ∀ k, x k ∈ V) (hn : Twice x)
    {f : I → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ k, f (x k) ≤ 2 * ∑ a ∈ V, f a := by
  rw [← sum_fiberwise_of_maps_to' (g := x) (fun k _ => hx k) f, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn a) (hf a)

theorem sum_pairs {x : K → I} {V : Finset I} (hx : ∀ k, x k ∈ V) (hn : Twice x)
    {f : I → I → ℝ} (hf : ∀ a b, 0 ≤ f a b) :
    ∑ k, ∑ l, f (x k) (x l) ≤ 4 * ∑ a ∈ V, ∑ b ∈ V, f a b := by
  refine (sum_le_sum (s := univ) fun k _ => sum_twice hx hn (hf (x k))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_twice hx hn
    (f := fun a => ∑ b ∈ V, f a b) (fun a => sum_nonneg fun b _ => hf a b))
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

variable {γ C ε : ℝ}

private theorem clip (hg : 1 < γ) {z L : ℝ} (hz : 0 ≤ z) (hl : 0 < L) :
    z ≤ L + z ^ γ / L ^ (γ - 1) := by
  by_cases h : z ≤ L
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hd := lt_of_not_ge h
  refine le_add_of_nonneg_of_le hl.le ((le_div_iff₀ (by positivity)).mpr ?_)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl.le hd.le
    (sub_nonneg.mpr hg.le)) hz).trans_eq ?_
  rw [mul_comm, ← Real.rpow_add_one (hl.trans hd).ne', sub_add_cancel]

theorem sparse (hg : 1 < γ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Finset I} {H : Finset (I × I)} {f : I → I → ℝ} {B : ℝ},
      0 ≤ B → (∀ x y, 0 ≤ f x y) → (∑ x ∈ V, ∑ y ∈ V, f x y ^ γ) ≤ C * B →
      (H.card : ℝ) ≤ δ * B →
      (∑ x ∈ V, ∑ y ∈ V, if (x,y) ∈ H then f x y else 0) ≤ ε * B := by
  obtain ⟨L,hl,hc'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hg)).eventually (eventually_ge_atTop (2*C/ε)))).exists
  refine ⟨ε/(2*L), by positivity, ?_⟩
  intro V H f B hb hf hu hh
  let A := (V ×ˢ V).filter (fun p => p ∈ H)
  have hcard : (A.card : ℝ) ≤ ε/(2*L) * B := by
    refine le_trans ?_ hh
    exact Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2))
  have hsum : ∑ p ∈ A, f p.1 p.2 ^ γ ≤ C * B := by
    refine le_trans ?_ hu
    rw [← sum_product']
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun p _ _ => Real.rpow_nonneg (hf _ _) _)
  have ht : C / L ^ (γ - 1) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h := (div_le_iff₀ he).mp hc'
    linarith only [h]
  rw [← sum_product', ← sum_filter]
  refine (sum_le_sum (s := A) fun p _ => clip hg (hf p.1 p.2) hl).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div]
  refine (add_le_add (mul_le_mul_of_nonneg_right hcard hl.le)
    (div_le_div_of_nonneg_right hsum (by positivity))).trans ?_
  rw [mul_div_right_comm]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht hb)).trans_eq ?_
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
