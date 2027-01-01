module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Move
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

/-! The real lag discount on a longer block retains a strictly
positive reserve of exponential decay on the original block. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Real (exp log)

variable {X E K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {P : Family ℕ X (Flow.Seq E)}
    {V : ℕ → Family ℕ X (Flow.Column X K)} {S : Family ℕ X (Flow.Seq (Flow.Column X K))}

theorem lag_double (k : ℕ) :
    lag_rate (2*k) + lag_rate (2*k) = lag_rate k := by
  rw [lag_rate,lag_rate,Nat.cast_mul,Nat.cast_ofNat,← add_div,← two_mul,
    mul_div_mul_left _ _ two_ne_zero]

theorem inv_discount (hk : k ≠ 0) (i : ℕ) :
    (discount (2*k) i)⁻¹ ≤ exp (lag_rate k * i) := by
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  rw [discount,half_pow,← Real.exp_neg,Real.exp_le_exp,neg_mul,neg_neg]
  have hn : ((i/(2*k):ℕ):ℝ) * (2*k) ≤ i := by
    exact_mod_cast Nat.div_mul_le_self i (2*k)
  rw [lag_rate,div_mul_eq_mul_div,le_div_iff₀ (mul_pos two_pos hp)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (Real.log_nonneg one_le_two)

theorem unscale_norm (hk : k ≠ 0) (i : ℕ) (z : Flow.Seq E) :
    ‖unscale (2*k) i z‖ ≤ exp (lag_rate k * i) * ‖z‖ := by
  rw [unscale_apply,norm_smul_of_nonneg (inv_pos.mpr (discount_pos _ _)).le]
  exact mul_le_mul (inv_discount hk i) (Flow.Seq.norm_apply z i) (norm_nonneg _) (Real.exp_pos _).le

theorem lag_reserve (k : ℕ) (x : ℕ) :
    exp (lag_rate (2*k) * x) =
      exp (-lag_rate (2*k) * x) * exp (lag_rate k * x) := by
  rw [← Real.exp_add,← lag_double k]
  congr 1
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Every fixed coefficient of a bounded sequence of lagged maps
has a negligible tail outside sufficiently large logarithmic
windows, with one common estimate for every direction. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Real (exp log)

variable {X E K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {P : Family ℕ X (Flow.Seq E)}
    {V : ℕ → Family ℕ X (Flow.Column X K)} {S : Family ℕ X (Flow.Seq (Flow.Column X K))}

def longBlock (k : ℕ) := 2 * (2*k)

theorem longBlock_ne (hk : k ≠ 0) : longBlock k ≠ 0 :=
  mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero hk)

theorem lag_tail (hw : PositiveScale l w) (hk : k ≠ 0) (n N : ℕ) :
    ∀ᶠ b in atTop, ∀ {P : Family ℕ X (Flow.Seq E)}, BoundedCoeff l P →
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x : X) i, depth w b s ≤ i →
      ‖unscale (longBlock k) i (P s n (fun _ => x))‖ ≤
        C * ‖w s ^ N * ‖x‖ ^ n‖ * exp (lag_rate k * i) := by
  have hk' : 2*k ≠ 0 := mul_ne_zero two_ne_zero hk
  have hr := lag_rate_pos hk'
  filter_upwards [hw.decay (J := fun b s => depth w b s) hr (lower_depth w) N] with b hb P hp
  obtain ⟨A,hA,hp'⟩ := (hp n).exists_pos
  obtain ⟨B,hB,hb'⟩ := hb.exists_pos
  refine ⟨A*B,(mul_pos hA hB).le,?_⟩
  filter_upwards [hp'.bound,hb'.bound] with s hs ht x i hi
  rw [Real.norm_of_nonneg zero_le_one,mul_one] at hs
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at ht
  have hy : exp (-lag_rate (2*k) * i) ≤ B * ‖w s ^ N‖ :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hi)
      (neg_nonpos.mpr hr.le))).trans ht
  have hx : ‖P s n (fun _ => x)‖ ≤ A * ‖x‖^n := by
    have hd := (P s n).le_opNorm (fun _ => x)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right hs (pow_nonneg (norm_nonneg _) _))
  refine (unscale_norm hk' i (P s n (fun _ => x))).trans ?_
  rw [lag_reserve k i]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le) hx
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) n)]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

end
