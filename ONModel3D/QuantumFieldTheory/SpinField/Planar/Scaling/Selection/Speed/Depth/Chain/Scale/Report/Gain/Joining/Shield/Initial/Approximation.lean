module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Limit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pass the weighted estimate to the finite restart without taking
a common minimum over all alphabets. The restart may depend on the
entire finite batch. Test functions may depend on the restart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Filter
open scoped Topology
open UniqueCFT.Report (Law)

variable {A : Type} [Fintype A] {p q p' q' : Law A} {α α' χ ε b : ℝ}

private theorem perturb {f : A → ℝ} (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, |α' * p'.mass x - α * p.mass x| ≤ b*q.mass x) :
    |α' * p'.mean f - α * p.mean f| ≤ b*q.mean f := by
  simp only [Law.mean,mul_sum,← sum_sub_distrib,← mul_assoc]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (hf x)]
  exact mul_le_mul_of_nonneg_right (h x) (hf x)

theorem Weighted.relax (h : Weighted α p q ε χ) (he : 0 ≤ ε)
    (hχ : 0 ≤ χ) (hu : χ ≤ 1) (hb : 0 < b)
    (hp : ∀ x, |α'*p'.mass x - α*p.mass x| ≤ b*q.mass x)
    (hq : ∀ x, |q'.mass x - q.mass x| ≤ b*q.mass x)
    (hl : ∀ x, q.mass x ≤ 2*q'.mass x) :
    Weighted α' p' q' ((b+ε+b)*2^χ) χ := by
  intro f hf
  by_cases hn : 0 < q.mean f
  · have hx := Real.rpow_le_rpow_of_exponent_ge hn (q.mean_le (fun x => (hf x).2)) hu
    rw [Real.rpow_one] at hx
    have hb' := mul_le_mul_of_nonneg_left hx hb.le
    have ha := (perturb (fun x => (hf x).1) hp).trans hb'
    have hd := (perturb (p := q) (p' := q') (α := 1) (α' := 1)
      (fun x => (hf x).1) (by simpa only [one_mul] using hq)).trans hb'
    rw [one_mul,one_mul,abs_sub_comm] at hd
    have ht : q.mean f ≤ 2*q'.mean f := by
      rw [Law.mean,Law.mean,mul_sum]
      exact sum_le_sum fun x _ =>
        (mul_le_mul_of_nonneg_right (hl x) (hf x).1).trans_eq (mul_assoc ..)
    rw [mul_assoc (b+ε+b),← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
      (q'.mean_nonneg fun x => (hf x).1)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn.le ht hχ) (by positivity))
    rw [add_mul,add_mul]
    exact (abs_sub_le _ (q.mean f) _).trans
      (add_le_add ((abs_sub_le _ (α*p.mean f) _).trans (add_le_add ha (h f hf))) hd)
  rw [zero_test hf hn,Law.mean_const,Law.mean_const,mul_zero,sub_zero,abs_zero]
  positivity

theorem Weighted.eventually {ι : Type*} {l : Filter ι} {P Q : ι → Law A} {a : ι → ℝ}
    (h : Weighted α p q ε χ) (he : 0 ≤ ε) (hχ : 0 ≤ χ) (hu : χ ≤ 1) (hb : 0 < b)
    (hp : ∀ x, Tendsto (fun i => a i * (P i).mass x) l (𝓝 (α*p.mass x)))
    (hq : ∀ x, Tendsto (fun i => (Q i).mass x) l (𝓝 (q.mass x))) :
    ∀ᶠ i in l, Weighted (a i) (P i) (Q i) ((b+ε+b)*2^χ) χ := by
  have ha : ∀ᶠ i in l, ∀ x, |a i*(P i).mass x - α*p.mass x| ≤ b*q.mass x :=
    eventually_all.mpr fun x => ((hp x).sub_const _).abs.eventually_le_const
      (by rw [sub_self,abs_zero]; exact mul_pos hb (q.positive x))
  have hd : ∀ᶠ i in l, ∀ x, |(Q i).mass x - q.mass x| ≤ b*q.mass x :=
    eventually_all.mpr fun x => ((hq x).sub_const _).abs.eventually_le_const
      (by rw [sub_self,abs_zero]; exact mul_pos hb (q.positive x))
  have hl : ∀ᶠ i in l, ∀ x, q.mass x ≤ 2*(Q i).mass x :=
    eventually_all.mpr fun x => ((hq x).const_mul 2).eventually_const_le
      (by linarith only [q.positive x])
  filter_upwards [ha,hd,hl] with i hi hj hk
  exact h.relax he hχ hu hb hi hj hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
