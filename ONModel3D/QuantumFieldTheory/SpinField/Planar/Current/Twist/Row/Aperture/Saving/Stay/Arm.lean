module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Tally
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Word

/-! Place the observation exactly between the two arms. Reversing
only the first arm identifies its clock with the one elapsed before
the corresponding visit in the original bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {K : (I → ℝ) → Reading I}

def arm (x : I) (U : I × I) (K : (I → ℝ) → Reading I) (u v : List I) :=
  bare g x U.1 u * bare g x U.2 v * integrate u (fun p => integrate v (K p) p) 1 / Z g 1

def cost (x : I) (U : I × I) (K : (I → ℝ) → Reading I) :=
  ∑' u, ∑' v, arm g x U K u v

theorem arm_cut (x : I) (U : I × I) (hk : Measurable (Function.uncurry K)) (u v : List I) :
    arm g x U K (x::u.reverse) (x::v) =
      bare g U.1 U.2 (u++x::v) * stamp K x u v 1 / Z g 1 := by
  have hm : Measurable fun p => integrate (x::v) (K p) p :=
    measurable_integrate' _ (F := K) hk measurable_id
  rw [arm,stamp,← Signed.bare_cut,← Signed.integrate_reverse (u++[x]) hm]
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append]

theorem cost_slots (x : I) (U : I × I) (hk : Measurable (Function.uncurry K)) :
    cost g x U K = ∑' w, bare g U.1 U.2 w * slots K x w 1 / Z g 1 := by
  rw [cost,Cut.tsum_start g x U.1 _ (fun u hu => by simp [arm,hu]),
    ← (List.reverse_involutive.toPerm _).tsum_eq]
  let J (w u v : List I) := bare g U.1 U.2 w *
    (if u++x::v = w then stamp K x u v 1 else 0) / Z g 1
  have ht : (∑' w, bare g U.1 U.2 w * slots K x w 1 / Z g 1) =
      ∑' u, ∑' v, ∑' w, J w u v := by
    have he (w) : bare g U.1 U.2 w * slots K x w 1 / Z g 1 = ∑' u, ∑' v, J w u v := by
      simp only [J,slots,div_eq_mul_inv,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
    simp only [he]
    rw [tsum_comm]
    exact tsum_congr fun _ => tsum_comm
  rw [ht]
  refine tsum_congr fun u => ?_
  rw [Cut.tsum_start g x U.2 _ (fun v hv => by simp [arm,hv])]
  refine tsum_congr fun v => ?_
  rw [tsum_eq_single (u++x::v) fun w hw => by simp [J,Ne.symm hw]]
  simpa [J] using arm_cut g x U hk u v

theorem cost_tally (Y : Finset I) (U : I × I) (hk : Measurable (Function.uncurry K)) :
    (∑ x ∈ Y, cost g x U K) = ∑' w, bare g U.1 U.2 w * tally Y K w 1 / Z g 1 := by
  simp only [cost_slots g _ U hk,tally,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul,
    Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]

/-- The full price for all possible placements is an interval length
times the ordinary probability weight of hitting the set. -/
theorem cost_le (Y : Finset I) (U : I × I) (m : ℝ) {h : (I → ℝ) → ℝ}
    (hh : Measurable h) :
    (∑ x ∈ Y, cost g x U (sample Y m h (Z g))) ≤
      ENNReal.ofReal m * ∑' w, if ∃ i ∈ w, i ∈ Y then ordinary g 1 U.1 U.2 w else 0 := by
  rw [cost_tally g Y U (measurable_sample Y m hh (measurable_Z g)),← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  by_cases hw : ∃ i ∈ w, i ∈ Y
  · rw [ite_eq_left hw]
    refine (ENNReal.div_le_div_right (mul_le_mul_right
      (tally_le Y m hh (measurable_Z g) w 1) _) _).trans_eq ?_
    rw [mul_left_comm,bare_vacuum,mul_div_assoc,mul_comm (Z g 1),
      ENNReal.mul_div_cancel_right (Z_pos g 1).ne' (Z_top g 1)]
  rw [tally_miss hw,mul_zero,ENNReal.zero_div]
  exact bot_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay
end
