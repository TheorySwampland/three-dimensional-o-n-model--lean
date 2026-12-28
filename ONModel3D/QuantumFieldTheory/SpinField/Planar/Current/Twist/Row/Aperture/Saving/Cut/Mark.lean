module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Word
import Mathlib.Tactic.Ring

/-! A bridge marked by its actual time at a vertex, with its full spatial word retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {F : Reading I}

/-- Splitting one occurrence into two positive holding times is
one additional primitive at its vertex. -/
theorem pair_slice (q : I → ℝ) (x a b : I) (hF : Measurable F) (u v : List I) :
    pair g q x a b F (x::u.reverse) (x::v) =
      bare g a b (u++x::v) * primitive x (integrate (u++x::v) (Z g * F)) q / Z g q := by
  rw [pair,integrate,Signed.integrate_reverse u (measurable_integrate (x::v)
    ((measurable_Z g).mul hF)),← Signed.integrate_append,← Signed.bare_cut]

theorem marked_word (q : I → ℝ) (x a b : I) (hF : Measurable F) (w : List I) :
    Marked.read g q a b (fun r => F r * ENNReal.ofReal (q x-r x)) w =
      (w.count x : ℝ≥0∞) *
      (bare g a b w * primitive x (integrate w (Z g * F)) q / Z g q) := by
  have hm : Measurable (fun r => F r * ENNReal.ofReal (q x-r x)) :=
    hF.mul (measurable_const.sub (measurable_pi_apply x)).ennreal_ofReal
  have he := bare_word g hm q a b w
  have hs : Z g * (fun r => F r * ENNReal.ofReal (q x-r x)) =
      spend x (q x) (Z g * F) := by
    funext r
    simp only [Pi.mul_apply,spend]
    ring
  rw [hs,integrate_spend _ _ ((measurable_Z g).mul hF) le_rfl,spend,sub_self,
    ENNReal.ofReal_zero,zero_mul,zero_add] at he
  have hh := congrArg (· / Z g q) he
  rw [mul_comm (Z g q),ENNReal.mul_div_cancel_right (Z_pos g q).ne' (Z_top g q)] at hh
  rw [← hh,div_eq_mul_inv,div_eq_mul_inv]
  ring

/-- Arbitrary spatial restrictions survive the time mark. Cutting
and reversing the incoming half gives a pair of co-rooted arms with
one common vacuum and no loss of multiplicity. -/
theorem marked (q : I → ℝ) (x a b : I) (H : Kernel I) (hF : Measurable F) :
    (∑' w, H w * Marked.read g q a b (fun r => F r * ENNReal.ofReal (q x-r x)) w) =
      ∑' u, ∑' v, H (u.reverse ++ v.tail) * pair g q x a b F u v := by
  let J : Kernel I := fun w => H w *
    (bare g a b w * primitive x (integrate w (Z g * F)) q / Z g q)
  refine Eq.trans (b := ∑' w, (w.count x : ℝ≥0∞) * J w) ?_ ?_
  · refine tsum_congr fun w => ?_
    rw [marked_word g q x a b hF]
    exact mul_left_comm ..
  rw [← Signed.tsum_cut x J]
  symm
  rw [tsum_start g x a _ (fun u hu => by simp [pair,hu]),
    ← (List.reverse_involutive.toPerm _).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [tsum_start g x b _ (fun v hv => by simp [pair,hv])]
  refine tsum_congr fun v => ?_
  change H ((x::u.reverse).reverse ++ (x::v).tail) * pair g q x a b F (x::u.reverse) (x::v) = _
  rw [pair_slice g q x a b hF]
  simp only [List.reverse_cons,List.reverse_reverse,List.tail_cons,List.append_assoc,
    List.singleton_append,J]

theorem marked_one (q : I → ℝ) (x a b : I) (H : Kernel I) :
    (∑' w, H w * Marked.read g q a b (fun r => ENNReal.ofReal (q x-r x)) w) =
      ∑' u, ∑' v, H (u.reverse ++ v.tail) * pair g q x a b 1 u v := by
  simpa only [Pi.one_apply,one_mul] using marked g q x a b H (F := 1) measurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut
end
