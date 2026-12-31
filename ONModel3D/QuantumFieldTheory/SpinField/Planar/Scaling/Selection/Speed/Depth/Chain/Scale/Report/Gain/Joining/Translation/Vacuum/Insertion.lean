module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact complex insertion is the local object times the exponential of a deletion. Keep self-exclusion in its absolute budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I : Type*} {G : Gas I} {a : I → ℂ} {r w : I → ℝ} {rank : I → ℕ}
    {s : Finset I} {i : I}

/-- The extra factor two pays for passing from a small increment to its logarithm. -/
structure Reserve (G : Gas I) (a : I → ℂ) (r w : I → ℝ) (s : Finset I) : Prop where
  unit : ∀ i, 1 ≤ r i
  budget : G.Small (fun i => 2*r i*‖a i‖) w s

theorem Reserve.small (h : Reserve G a r w s) : G.Small a w s := by
  refine h.budget.mono fun i _ => ?_
  have hp := h.unit i
  have hi : 1 ≤ 2*r i := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hi) (norm_nonneg _))]
  exact le_mul_of_one_le_left (norm_nonneg _) hi

theorem Reserve.restrict (h : Reserve G a r w s) {t : Finset I} (ht : t ⊆ s) :
    Reserve G a r w t := ⟨h.unit,h.budget.restrict ht⟩

def increment (G : Gas I) (rank : I → ℕ) (a : I → ℂ) (i : I) (t : Finset I) :=
  a i * Complex.exp (value G rank a (G.avoid t {i}) - value G rank a t)

theorem Reserve.insertion (h : Reserve G a r w (insert i s)) (hi : i ∉ s)
    (hr : Set.InjOn rank ↑(insert i s)) :
    value G rank a (insert i s) - value G rank a s =
      Complex.log (1 + increment G rank a i s) := by
  have hs : G.Small a w s := h.small.restrict (subset_insert i s)
  have hr' := hr.mono (show (s : Set I) ⊆ ↑(insert i s) from subset_insert ..)
  have ha := G.avoid_subset s {i}
  rw [Mayer.insertion hi hr h.small,add_sub_cancel_right,increment,Complex.exp_sub,
    exponential (hr'.mono (coe_subset.mpr ha)) (hs.restrict ha),exponential hr' hs,
    G.insert_eq _ hi,add_div,div_self hs.nonzero,mul_div_assoc]

theorem Reserve.price (h : Reserve G a r w (insert i s)) (hi : i ∉ s) :
    2*r i * (‖a i‖ * exp (∑ j ∈ G.contact s i, w j)) ≤ w i / exp (w i) := by
  have hp : 0 ≤ r i := zero_le_one.trans (h.unit i)
  have he := h.budget.cost hi
  rw [G.removed,Real.norm_of_nonneg (by positivity : 0 ≤ 2*r i*‖a i‖),Real.exp_add] at he
  rw [le_div_iff₀ (Real.exp_pos _)]
  exact le_trans (le_of_eq (by ring)) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
