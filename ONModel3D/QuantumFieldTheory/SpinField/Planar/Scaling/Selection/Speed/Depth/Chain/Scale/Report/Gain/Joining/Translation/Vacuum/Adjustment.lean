module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Root
import Mathlib.Tactic.Ring

/-! Pass from the logarithmic coefficients to the multiplicative correction. Summing over all labels at one site costs only the activity budget there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I X : Type*} {G : Gas I} {a : I → ℂ} {r w : I → ℝ} {rank : I → ℕ}
    {s : Finset I} {i : I}

def correction (G : Gas I) (rank : I → ℕ) (a : I → ℂ) (t : Finset I) :=
  Complex.exp (-difference (value G rank a) t) - 1

theorem Reserve.correction_le (h : Reserve G a r w s) (hr : Set.InjOn rank ↑s)
    {t : Finset I} (ht : t ∈ Mayer.roots s i) :
    ‖correction G rank a t‖ ≤ 2 * ‖difference (value G rank a) t‖ := by
  have hi := (Mayer.mem_roots.mp ht).1 (Mayer.mem_roots.mp ht).2
  have he : Mayer.weight r t * ‖difference (value G rank a) t‖ ≤
      Mayer.root r s (value G rank a) i :=
    single_le_sum (f := fun u => Mayer.weight r u * ‖difference (value G rank a) u‖)
      (fun u _ => mul_nonneg (Mayer.nonnegative h.unit u) (norm_nonneg _)) ht
  have hl : ‖-difference (value G rank a) t‖ ≤ 1 := by
    rw [norm_neg]
    exact (le_mul_of_one_le_left (norm_nonneg _) (Mayer.one_le h.unit t)).trans
      (he.trans ((h.root hr hi).trans (price_one _)))
  simpa only [correction,norm_neg] using Complex.norm_exp_sub_one_le hl

theorem Reserve.adjustment (h : Reserve G a r w s) (hr : Set.InjOn rank ↑s) (hi : i ∈ s) :
    ∑ t ∈ Mayer.roots s i, Mayer.weight r t * ‖correction G rank a t‖ ≤ 2*w i := by
  have he := (h.root hr hi).trans (price_self (h.budget.nonneg i hi))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he zero_le_two)
  rw [Mayer.root,mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (h.correction_le hr ht) (Mayer.nonnegative h.unit _)

theorem Reserve.at_site (h : Reserve G a r w s) (hr : Set.InjOn rank ↑s)
    (U : I → Finset X) (x : X) :
    ∑ t ∈ s.powerset with x ∈ t.biUnion U, Mayer.weight r t * ‖correction G rank a t‖ ≤
      2 * ∑ i ∈ s with x ∈ U i, w i := by
  refine (Gas.charge (w := fun t => Mayer.weight r t * ‖correction G rank a t‖)
    (fun t => mul_nonneg (Mayer.nonnegative h.unit t) (norm_nonneg _))
    (s.filter fun i => x ∈ U i) (Mayer.roots s) ?_).trans ?_
  · intro t ht
    obtain ⟨ha,hb⟩ := mem_filter.mp ht
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hb
    exact ⟨i,mem_filter.mpr ⟨mem_powerset.mp ha hi,hx⟩,Mayer.mem_roots.mpr ⟨mem_powerset.mp ha,hi⟩⟩
  rw [mul_sum]
  exact sum_le_sum fun i hi => h.adjustment hr (mem_filter.mp hi).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
