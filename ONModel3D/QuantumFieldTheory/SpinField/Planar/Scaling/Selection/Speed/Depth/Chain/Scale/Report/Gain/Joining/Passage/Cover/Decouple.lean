module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Witness
import Mathlib.Tactic.Linarith

/-! Replace the interior by a draw conditional on the wall. The
same product average results if the exterior is redrawn instead. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover

open Finset Trace
open scoped Classical

variable {X W C E : Type} [Fintype X] [Fintype C] [Fintype E] {p : X → ℝ}

theorem commute (hp : ∀ x ∈ univ, 0 < p x) (w : X → W) (c : X → C) (e : X → E)
    (u : W → C → E → ℝ) :
    (∑ x, p x * ∑ b, conditional univ p w c (w x) b * u (w x) b (e x)) =
      ∑ x, p x * ∑ j, conditional univ p w e (w x) j * u (w x) (c x) j := by
  refine (condition_mean hp w e
    (fun r => ∑ b, conditional univ p w c r.1 b * u r.1 b r.2)).symm.trans ?_
  refine Eq.trans ?_ (condition_mean hp w c
    (fun r => ∑ j, conditional univ p w e r.1 j * u r.1 r.2 j))
  refine sum_congr rfl fun x _ => congrArg (p x * ·) ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem decouple (hp : ∀ x ∈ univ, 0 < p x) (w : X → W) (c : X → C) (e : X → E)
    (u : W → C → E → ℝ) (hu : ∀ v b j, |u v b j| ≤ 2)
    (hz : (∑ x, p x * ∑ j, conditional univ p w e (w x) j * u (w x) (c x) j) = 0) :
    (∑ x, p x * u (w x) (c x) (e x)) ≤
      2 * cost univ p (joint w e) c Prod.fst := by
  rw [← commute hp w c e u] at hz
  refine (condition_mean hp (joint w e) c (fun r => u r.1.1 r.2 r.1.2)).symm.trans_le ?_
  rw [← sub_zero (∑ x, p x * _),← hz,← sum_sub_distrib,cost,mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_sub,mul_left_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (hp x hx).le
  rw [← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun b _ => ?_
  simp only [joint]
  rw [← sub_mul,mul_comm (2:ℝ)]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (hu _ _ _) (abs_nonneg _)))

variable {Z A : Type} [Fintype A] [Nonempty X]

theorem centered (hp : ∀ x ∈ univ, 0 < p x) (h : X → Z) (a : X → A)
    (w : X → W) (e : X → E)
    (he : ∀ x y, h x = h y →
      conditional univ p w e (w x) = conditional univ p w e (w y))
    (v : Z → A → E → ℝ)
    (hv : ∀ x j, (∑ b, conditional univ p h a (h x) b * v (h x) b j) = 0) :
    (∑ x, p x * ∑ j, conditional univ p w e (w x) j * v (h x) (a x) j) = 0 := by
  obtain ⟨r,hr⟩ := factor h (fun x => conditional univ p w e (w x)) he
  let k (z : Z) := conditional univ p w e (w (r z))
  have hk (x : X) : k (h x) = conditional univ p w e (w x) := (hr x).2
  simp_rw [← hk]
  refine (condition_mean hp h a (fun t => ∑ j, k t.1 j * v t.1 t.2 j)).symm.trans ?_
  refine sum_eq_zero fun x _ => ?_
  suffices (∑ b, conditional univ p h a (h x) b *
      ∑ j, k (h x) j * v (h x) b j) = 0 by rw [this,mul_zero]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  simp_rw [mul_left_comm _ (k (h x) j)]
  rw [← mul_sum,hv,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover
end
