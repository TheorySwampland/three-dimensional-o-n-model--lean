module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Remove
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An activity budget at each physical site gives the complex gas reserve and the cost of every marked cluster at that site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I X : Type*} {G : Gas I} {s : Finset I} {U : I → Finset X}
    {N : X → Finset X} {m : I → ℕ} {B : ℝ} {a : I → ℂ}

structure Local (G : Gas I) (s : Finset I) (U : I → Finset X)
    (N : X → Finset X) (m : I → ℕ) (B : ℝ) (a : I → ℂ) : Prop where
  contact : ∀ i ∈ s, ∀ j ∈ s, G.clash i j → ∃ x ∈ U i, ∃ y ∈ N x, y ∈ U j
  size : ∀ i ∈ s, (U i).card ≤ m i
  capacity : ∀ x, (N x).card * (2*B) ≤ 1
  charge : ∀ x, ∑ i ∈ s with x ∈ U i, ‖a i‖ * exp (3*(m i:ℝ)) ≤ B

def mark (m : I → ℕ) (i : I) := exp (2*(m i:ℝ))

def fee (U : I → Finset X) (m : I → ℕ) (a : I → ℂ) :=
  Gas.weighted U (fun i => 2 * mark m i * ‖a i‖) 1

theorem Local.site (h : Local G s U N m B a) (x : X) :
    ∑ i ∈ s with x ∈ U i, fee U m a i ≤ 2*B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.charge x) zero_le_two)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hm : ((U i).card:ℝ) ≤ m i := by exact_mod_cast h.size i (mem_filter.mp hi).1
  rw [fee,Gas.weighted,mark,Real.norm_of_nonneg (by positivity : 0 ≤ 2*exp (2*(m i:ℝ))*‖a i‖),
    mul_one,mul_right_comm 2,mul_assoc,← Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem Local.reserve (h : Local G s U N m B a) : Reserve G a (mark m) (fee U m a) s :=
  ⟨fun i => Real.one_le_exp_iff.mpr (by positivity),Gas.rooted U N h.contact h.capacity h.site⟩

theorem Local.adjust (h : Local G s U N m B a) {rank : I → ℕ} (hr : Set.InjOn rank ↑s)
    (x : X) :
    ∑ t ∈ s.powerset with x ∈ t.biUnion U,
      ‖correction G rank a t‖ * exp (2*((∑ i ∈ t, m i:ℕ):ℝ)) ≤ 4*B := by
  have he := h.reserve.at_site hr U x
  have hv (t : Finset I) : Mayer.weight (mark m) t =
      exp (2*((∑ i ∈ t, m i:ℕ):ℝ)) := by
    simp only [Mayer.weight,mark,← Real.exp_sum,← mul_sum,Nat.cast_sum]
  refine le_trans ?_ (le_trans he ?_)
  · exact le_of_eq (sum_congr rfl fun t _ => by rw [hv,mul_comm])
  linarith only [h.site x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
