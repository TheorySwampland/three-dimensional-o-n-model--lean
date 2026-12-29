module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Overlap
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Ring

/-! Restricting to a subrecord contracts the symmetric contrast moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Finset Reference
open Meet (contrast)
open Meet.Reading (fiber project record signed_fiber)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {W V : Finset Site}

theorem contrast_moment_mono (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) (h : W ⊆ V) {k : ℕ} (hk : 0 < k) :
    (record p q W).moment k ≤ (record p q V).moment k := by
  let m (S : Finset Site) (x : ↥S → A) := (entries p S x + entries q S x) / 2
  let c (S : Finset Site) (x : ↥S → A) := contrast (entries p S x) (entries q S x)
  let J (y : ↥W → A) := univ.filter fun x => project h x = y
  have hm (S : Finset Site) (x : ↥S → A) : 0 < m S x :=
    div_pos (add_pos (hp S x) (hq S x)) zero_lt_two
  have hmass (y) : (∑ x ∈ J y, m V x) = m W y := by
    have hf (z : Letters A) : (∑ x ∈ J y, entries z V x) = entries z W y :=
      fiber z.toMeasure h y
    simp only [m, ← sum_div, sum_add_distrib, hf]
  have hpoint (S : Finset Site) (x : ↥S → A) :
      m S x * c S x = (entries p S x - entries q S x) / 2 := by
    unfold m c contrast
    rw [div_mul_div_comm, mul_comm (2 : ℝ), ← div_div, mul_div_cancel_left₀ _
      (add_pos (hp S x) (hq S x)).ne']
  have hsigned (y) : (∑ x ∈ J y, m V x * c V x) = m W y * c W y := by
    simp only [J, hpoint, ← sum_div, signed_fiber p q h y]
  have hpart (y) : m W y * |c W y| ^ k ≤ ∑ x ∈ J y, m V x * |c V x| ^ k := by
    let u (x : ↥V → A) := m V x / m W y
    have hsum : (∑ x ∈ J y, u x) = 1 := by
      simp only [u, ← sum_div, hmass, div_self (hm W y).ne']
    have havg : (∑ x ∈ J y, u x * c V x) = c W y := by
      simp only [u, div_mul_eq_mul_div, ← sum_div, hsigned, mul_div_cancel_left₀ _ (hm W y).ne']
    have habs : |c W y| ≤ ∑ x ∈ J y, u x * |c V x| := by
      rw [← havg]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      rw [abs_mul, abs_of_pos (div_pos (hm V x) (hm W y))]
    have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (J y) u (fun x => |c V x|)
      (fun x _ => (div_pos (hm V x) (hm W y)).le) hsum (fun x _ => abs_nonneg _)
      (show 1 ≤ (k : ℝ) from Nat.one_le_cast.mpr hk)
    simp only [Real.rpow_natCast] at hJ
    have hle := (pow_le_pow_left₀ (abs_nonneg _) habs k).trans hJ
    simp only [u, div_mul_eq_mul_div, ← sum_div] at hle
    simpa only [mul_comm (m W y)] using (le_div_iff₀ (hm W y)).mp hle
  change (∑ y, m W y * |c W y| ^ k) ≤ ∑ x, m V x * |c V x| ^ k
  calc
    _ ≤ ∑ y, ∑ x ∈ J y, m V x * |c V x| ^ k := sum_le_sum fun y _ => hpart y
    _ = _ := sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := project h)
      (fun _ _ => mem_univ _) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
