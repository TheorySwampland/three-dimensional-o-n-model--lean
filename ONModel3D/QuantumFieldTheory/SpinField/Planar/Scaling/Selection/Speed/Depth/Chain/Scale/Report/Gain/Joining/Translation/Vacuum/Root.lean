module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Insertion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The absolute weighted Mayer sum is uniformly bounded at each root. The estimate is independent of the surrounding volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I : Type*} {G : Gas I} {a : I → ℂ} {r w : I → ℝ} {rank : I → ℕ}
    {s : Finset I} {i : I}

theorem price_one (x : ℝ) : x / exp x ≤ 1 := by
  rw [div_le_one (Real.exp_pos _)]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem price_self {x : ℝ} (hx : 0 ≤ x) : x / exp x ≤ x :=
  div_le_self hx (Real.one_le_exp_iff.mpr hx)

theorem Reserve.mass (h : Reserve G a r w (insert i s)) (hi : i ∉ s)
    (ih : ∀ j ∈ s, Mayer.root r s (value G rank a) j ≤ w j) :
    2*r i * Mayer.mass r s (increment G rank a i) ≤ w i / exp (w i) := by
  let F := value G rank a
  have ht := Mayer.delete_bound G s F h.unit i
  have he := ht.trans (sum_le_sum fun j hj => ih j (mem_filter.mp hj).1)
  have hr := zero_le_one.trans (h.unit i)
  rw [show increment G rank a i = fun t =>
    a i * Complex.exp (F (G.avoid t {i}) - F t) from rfl,Mayer.mass_const_mul]
  refine le_trans ?_ (h.price hi)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity)
  exact (Mayer.mass_exp h.unit s (fun t => F (G.avoid t {i}) - F t)).trans
    (Real.exp_le_exp.mpr he)

theorem Reserve.root (h : Reserve G a r w s) (hr : Set.InjOn rank ↑s) (hi : i ∈ s) :
    Mayer.root r s (value G rank a) i ≤ w i / exp (w i) := by
  induction s using Finset.strongInductionOn generalizing i with
  | _ s ih =>
    let v := s.erase i
    have hv : v ⊂ s := erase_ssubset hi
    have hn : i ∉ v := notMem_erase i s
    have hv' := h.restrict hv.1
    have hm := hr.mono (coe_subset.mpr hv.1)
    have he : insert i v = s := insert_erase hi
    have hh : Reserve G a r w (insert i v) := he.symm ▸ h
    have hr' : Set.InjOn rank ↑(insert i v) := he.symm ▸ hr
    have hb := hh.mass (rank := rank) hn fun j hj =>
      (ih v hv hv' hm hj).trans (price_self (hv'.budget.nonneg j hj))
    have hp : 0 ≤ r i := zero_le_one.trans (h.unit i)
    have hl : Mayer.mass r v (increment G rank a i) ≤ 1/2 := by
      have h₁ : 2 ≤ 2*r i := by linarith only [h.unit i]
      have h₂ := mul_le_mul_of_nonneg_right h₁ (Mayer.nonneg h.unit v (increment G rank a i))
      linarith only [h₂,hb,price_one (w i)]
    rw [← he,Mayer.root_insert _ _ hn]
    have eq : Mayer.mass r v (fun t => value G rank a (insert i t) - value G rank a t) =
        Mayer.mass r v (fun t => Complex.log (1 + increment G rank a i t)) := by
      refine Mayer.congr fun t ht => ?_
      have hs := insert_subset_insert i ht
      exact (hh.restrict hs).insertion (notMem_mono ht hn) (hr'.mono (coe_subset.mpr hs))
    rw [eq]
    refine (mul_le_mul_of_nonneg_left (Mayer.mass_log h.unit hl) hp).trans ?_
    rw [← mul_assoc,mul_comm (r i)]
    exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
