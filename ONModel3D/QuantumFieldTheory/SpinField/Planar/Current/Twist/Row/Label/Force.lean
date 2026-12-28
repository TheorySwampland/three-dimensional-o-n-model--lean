module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Absorb

/-! Average the cutoff inequality against the original ordinary
bridge. A relative second moment and the diagonal comparison
convert a deficit of the marked rectangle into a two-label loss. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open NonGaussian.Bridge
open NonGaussian.Bridge.Chain (see)
open Scaling.Thermal.Length.Weak.Loss (damage damage_continuous)
open Jump (loss)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) {q : I → ℝ} (P : α → I)
    {D : Finset α} {K m R A B b : ℝ} (W : Window D K) (y v : I)

theorem force_diagonal (hq : 0 ≤ q) (hm : 0 ≤ m) (hK : 0 ≤ K) (hR : 0 < R)
    (hl : ∀ i ∈ D, m ≤ rectangle G P (W.near i) (W.far i) q)
    (he : second G q D P y v ≤ R * diagonal G q D P y v)
    (ha : see G q y v (marked G q P W) ≤ m / 4 * diagonal G q D P y v) :
    (D.card:ℝ)^2 * m * diagonal G q D P y v ≤ 64 * R * K * loss G q D P y v := by
  have hf : Continuous (fun r => 8*R*(D.card:ℝ)^2*m*clock q D P r) :=
    continuous_const.mul (continuous_clock ..)
  have hj : Continuous (fun r => 8*R*(D.card:ℝ)^2*marked G q P W r) :=
    continuous_const.mul (continuous_marked ..)
  have hv : Continuous (fun r => (D.card:ℝ)^2*m*(clock q D P r)^2) :=
    continuous_const.mul ((continuous_clock ..).pow 2)
  have hh := Chain.see_mono G hq y v ((hf.sub hj).sub hv)
    (continuous_const.mul (damage_continuous G q D P))
    (fun _ _ hr => marked_absorb G q P W hm hK hR.le hl hr)
  erw [Chain.see_sub G hq y v (hf.sub hj) hv, Chain.see_sub G hq y v hf hj,
    Chain.see_mul, Chain.see_mul, Chain.see_mul, Chain.see_mul, first_moment G q D P y v hq] at hh
  unfold second at he
  change _ ≤ 64 * R * K * see G q y v (damage G q D P)
  apply le_of_mul_le_mul_left _ hR
  linarith only [hh, mul_le_mul_of_nonneg_left he (show 0 ≤ (D.card:ℝ)^2*m by positivity),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ 8*R*(D.card:ℝ)^2 by positivity)]

theorem force (hq : 0 ≤ q) (hD : D.Nonempty)
    (hm : 0 ≤ m) (hK : 0 ≤ K) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 < B)
    (hl : ∀ i ∈ D, m ≤ rectangle G P (W.near i) (W.far i) q)
    (hp : pairs G q D P y v * b ≤ A * D.card * m * diagonal G q D P y v)
    (he : second G q D P y v ≤ B * D.card * b * diagonal G q D P y v)
    (ha : see G q y v (marked G q P W) ≤ m / 4 * diagonal G q D P y v) :
    pairs G q D P y v ≤ 64 * A * B * K * loss G q D P y v := by
  have hn : 0 < (D.card:ℝ) := Nat.cast_pos.mpr hD.card_pos
  have hh := force_diagonal G P W y v hq hm hK (by positivity : 0 < B * D.card * b) hl he ha
  apply le_of_mul_le_mul_right _ (mul_pos hb hn)
  linarith only [mul_le_mul_of_nonneg_right hp hn.le, mul_le_mul_of_nonneg_left hh hA]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
