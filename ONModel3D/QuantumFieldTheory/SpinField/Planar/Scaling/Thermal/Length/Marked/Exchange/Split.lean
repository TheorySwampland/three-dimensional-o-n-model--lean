module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange.Time

/-! Extract v first. Its partner is either u or one of the two labelled
copies of y. This decomposition keeps both choices when sites coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange

open MeasureTheory NonGaussian.Bridge Chain Sector
open Current.Twist.Row.Label

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ} (x x' u v y : I)

def six (q : I → ℝ) : ℝ :=
  residual G q (Pi.single x' 1 + Pi.single x 1 + Pi.single v 1)
    (Pi.single y 1 + Pi.single y 1 + Pi.single u 1)

theorem split (hq : 0 ≤ q) :
    six G x x' u v y q =
      Chain.see G q v u (Arrival.four G x x' y y) +
      2 * Chain.see G q v y (Arrival.four G x x' y u) := by
  rw [six, extract G hq]
  let W (a : I) := ∫ t, residual G (t 0) (Pi.single x' 1 + Pi.single x 1)
    (Pi.single y 1 + Pi.single y 1 + Pi.single u 1 - Pi.single a 1) ∂NonGaussian.Bridge.Marked.law G q v a
  have h (b : I) : (∑ a, ((Pi.single b 1 : I → ℕ) a : ℝ) * W a) = W b := by
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _), Pi.single_eq_same,
      Nat.cast_one, one_mul]
    intro a _ ha
    rw [Pi.single_eq_of_ne ha, Nat.cast_zero, zero_mul]
  change ∑ a, (((Pi.single y 1 + Pi.single y 1 + Pi.single u 1 : I → ℕ) a) : ℝ) * W a = _
  simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [h y,h u]

  have ha : Pi.single y 1 + Pi.single y 1 + Pi.single u 1 - Pi.single y 1 =
      (Pi.single y 1 + Pi.single u 1 : I → ℕ) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  have hb : Pi.single y 1 + Pi.single y 1 + Pi.single u 1 - Pi.single u 1 =
      (Pi.single y 1 + Pi.single y 1 : I → ℕ) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Nat.add_sub_cancel]
  rw [add_comm, two_mul]
  unfold W
  rw [ha,hb]
  rfl

theorem finite (hq : 0 ≤ q) (hu : q ≤ 1) :
    six G x x' u v y q / 4 -
      response G q v u * (Arrival.four G x x' y y q / 2) ≤
      Visit.see G q x x' u v (fun r => q y - r y) := by
  have he : Chain.see G q v u (Arrival.four G x x' y y) ≤
      response G q v u * Arrival.four G x x' y y q := by
    rw [← see_const G hq v u]
    exact see_mono G hq v u (Arrival.four_continuous ..) continuous_const
      fun _ _ h => residual_mono G h _ _
  have hn : 0 ≤ Visit.see G q x x' u v (fun r => q y - r y) :=
    Visit.see_nonneg G x x' u v hq fun _ _ h => sub_nonneg.mpr (h y)
  rw [split G _ _ _ _ _ hq, time G _ _ _ _ _ hq hu]
  linarith only [he,hn,mul_nonneg (response_nonneg G q v u) (Arrival.four_nonneg G x x' y y q)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange
end
