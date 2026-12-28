module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Path

/-! The sum over every possible marked visit to a cell is bounded by
one interval length, even when the final clock fixes that interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I : Type} [Fintype I] [DecidableEq I] {Y : Finset I} {F : Reading I}
    {h : (I → ℝ) → ℝ} {K : (I → ℝ) → Reading I} {w : List I}

omit [Fintype I] in
theorem tally_miss (hw : ¬ ∃ i ∈ w, i ∈ Y) (q : I → ℝ) : tally Y K w q = 0 := by
  refine Finset.sum_eq_zero fun i hi => tsum_eq_zero_iff.mpr fun u =>
    tsum_eq_zero_iff.mpr fun v => ?_
  exact ite_eq_right fun (he : u ++ i::v = w) => hw ⟨i,by rw [← he]; simp,hi⟩

theorem tally_reserve (Y : Finset I) (m : ℝ) (hh : Measurable h) (hf : Measurable F)
    (w : List I) (q : I → ℝ) :
    tally Y (sample Y m h F) w q ≤ integrate w (reserve Y m h F q) q := by
  induction w generalizing q with
  | nil =>
    rw [tally_miss (by simp)]
    exact bot_le
  | cons i u ih =>
    rw [tally_cons (measurable_sample Y m hh hf)]
    have he : primitive i (tally Y (sample Y m h F) u) q ≤
        primitive i (fun p => integrate u (reserve Y m h F p) p) q :=
      lintegral_mono fun _ => ih _
    by_cases hi : i ∈ Y
    · rw [ite_eq_left hi]
      exact (add_le_add le_rfl he).trans (debit hi m hh hf u q)
    rw [ite_eq_right hi,zero_add]
    refine he.trans_eq ?_
    rw [integrate,primitive,primitive]
    refine lintegral_congr fun s => ?_
    have hs : Marked.stay Y (Function.update q i s) = Marked.stay Y q := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Function.update_of_ne (show a ≠ i by rintro rfl; contradiction)]
    have hu : reserve Y m h F (Function.update q i s) = reserve Y m h F q := by
      funext t
      simp only [reserve,hs]
    exact congrArg (fun f => integrate u f (Function.update q i s)) hu

theorem tally_le (Y : Finset I) (m : ℝ) (hh : Measurable h) (hf : Measurable F)
    (w : List I) (q : I → ℝ) :
    tally Y (sample Y m h F) w q ≤ ENNReal.ofReal m * integrate w F q := by
  refine (tally_reserve Y m hh hf w q).trans ?_
  rw [← integrate_smul w hf]
  exact mono w q fun _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_left ..)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay
