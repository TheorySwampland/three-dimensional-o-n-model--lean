module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Sample.Displaced
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Perturb
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A uniform replacement estimate for three integer heat segments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Complex
open Light.Ultra
open Light.Frequency (displacedSample)

private theorem norm_five {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C D E : H →L[ℂ] H) :
    ‖A*B*C*D*E‖ ≤ ‖A‖*‖B‖*‖C‖*‖D‖*‖E‖ := by
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

private theorem ordered_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X Y P P' Q Q' S S' : H →L[ℂ] H) (x y : H)
    (hP' : ‖P'‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) (hQ' : ‖Q'‖ ≤ 1) (hS : ‖S‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hPdiff : ‖P-P'‖ ≤ δ) (hQdiff : ‖Q-Q'‖ ≤ δ) (hSdiff : ‖S-S'‖ ≤ δ) :
    ‖inner ℂ x ((P*X*Q*Y*S) y) - inner ℂ x ((P'*X*Q'*Y*S') y)‖ ≤
      3*δ*(‖x‖*‖X‖*‖Y‖*‖y‖) := by
  have hsub : P*X*Q*Y*S - P'*X*Q'*Y*S' =
      (P-P')*X*Q*Y*S + P'*X*(Q-Q')*Y*S + P'*X*Q'*Y*(S-S') := by
    simp only [sub_mul,mul_sub]
    abel
  have h₁ : ‖(P-P')*X*Q*Y*S‖ ≤ δ*‖X‖*‖Y‖ :=
    (norm_five _ _ _ _ _).trans (by
      calc
        _ ≤ δ*‖X‖*1*‖Y‖*1 := by gcongr
        _ = _ := by simp)
  have h₂ : ‖P'*X*(Q-Q')*Y*S‖ ≤ δ*‖X‖*‖Y‖ :=
    (norm_five _ _ _ _ _).trans (by
      calc
        _ ≤ 1*‖X‖*δ*‖Y‖*1 := by gcongr
        _ = _ := by ring)
  have h₃ : ‖P'*X*Q'*Y*(S-S')‖ ≤ δ*‖X‖*‖Y‖ :=
    (norm_five _ _ _ _ _).trans (by
      calc
        _ ≤ 1*‖X‖*1*‖Y‖*δ := by gcongr
        _ = _ := by ring)
  have hop : ‖P*X*Q*Y*S - P'*X*Q'*Y*S'‖ ≤ 3*(δ*‖X‖*‖Y‖) := by
    rw [hsub]
    calc
      _ ≤ ‖(P-P')*X*Q*Y*S‖ + ‖P'*X*(Q-Q')*Y*S‖ + ‖P'*X*Q'*Y*(S-S')‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ δ*‖X‖*‖Y‖ + δ*‖X‖*‖Y‖ + δ*‖X‖*‖Y‖ := add_le_add (add_le_add h₁ h₂) h₃
      _ = _ := by ring
  rw [← inner_sub_right,← sub_apply]
  calc
    _ ≤ ‖x‖ * (‖P*X*Q*Y*S - P'*X*Q'*Y*S'‖ * ‖y‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ ≤ ‖x‖ * (3*(δ*‖X‖*‖Y‖)*‖y‖) := by gcongr
    _ = _ := by ring

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

theorem raw_sample_error (D : Flow E) (X Y : operators E) (x y : sections E)
    (p : ι) {r s e : ℝ} {L j : ℕ} (hr : 0 < r) (hL : (L : ℝ) = s*r)
    (hj : 0 < j) (hjL : j ≤ L) (he : 0 ≤ e) (A : E p →L[ℂ] E p) (hA : ‖A‖ ≤ 1)
    (hpower : ∀ m : ℕ, ‖D.T p ((((m : ℝ)*r⁻¹ : ℝ) : ℂ)*I) - A^m‖ ≤ (m : ℝ)*e) :
    let z : ℂ := ((j : ℝ)*r⁻¹ : ℝ)
    let B := 3*(L : ℝ)*e*(‖x.val p‖*‖X.val p‖*‖Y.val p‖*‖y.val p‖)
    ‖rawPlus D X Y x y s p z - displacedSample A (X.val p) (Y.val p) (x.val p) (y.val p) L (j : ℤ)‖ ≤ B ∧
    ‖rawMinus D X Y x y s p z - displacedSample A (X.val p) (Y.val p) (x.val p) (y.val p) L (-(j : ℤ))‖ ≤ B := by
  let z : ℂ := ((j : ℝ)*r⁻¹ : ℝ)
  let W (m : ℕ) : ℂ := (((m : ℝ)*r⁻¹ : ℝ) : ℂ)*I
  let T (m : ℕ) := D.T p (W m)
  have hRight : W L = (s : ℂ)*I := by
    dsimp only [W]
    rw [hL,mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]
  have hLeft : W (L-j) = ((s : ℂ)-z)*I := by
    dsimp only [W,z]
    rw [Nat.cast_sub hjL,sub_mul,hL,mul_assoc,mul_inv_cancel₀ hr.ne',mul_one,Complex.ofReal_sub]
  have hT (m : ℕ) : ‖T m‖ ≤ 1 := D.bound p _ (by
    simpa [W] using mul_nonneg (Nat.cast_nonneg m) (inv_nonneg.mpr hr.le))
  have hdiff {m : ℕ} (hm : m ≤ L) : ‖T m - A^m‖ ≤ (L : ℝ)*e :=
    (hpower m).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) he)
  have hneg : ¬ 0 ≤ -(j : ℤ) := (neg_lt_zero.mpr (Int.natCast_pos.mpr hj)).not_ge
  have hPlus : rawPlus D X Y x y s p z =
      inner ℂ (x.val p) ((T (L-j)*X.val p*T j*Y.val p*T L) (y.val p)) := by
    simp only [rawPlus,← hLeft,← hRight,T,W,z]
    rfl
  have hMinus : rawMinus D X Y x y s p z =
      inner ℂ (x.val p) ((T L*Y.val p*T j*X.val p*T (L-j)) (y.val p)) := by
    simp only [rawMinus,← hLeft,← hRight,T,W,z]
    rfl
  dsimp only
  rw [hPlus,hMinus]
  simp only [displacedSample,Int.natCast_nonneg,ite_true,Int.natAbs_natCast,ite_eq_right hneg,Int.natAbs_neg]
  have hδ : 0 ≤ (L : ℝ)*e := mul_nonneg (Nat.cast_nonneg _) he
  have hp := ordered_error (X.val p) (Y.val p) (T (L-j)) (A^(L-j)) (T j) (A^j) (T L) (A^L)
    (x.val p) (y.val p) (Light.Energy.contract_pow hA _) (hT _) (Light.Energy.contract_pow hA _) (hT _)
    hδ (hdiff (Nat.sub_le _ _)) (hdiff hjL) (hdiff le_rfl)
  have hm := ordered_error (Y.val p) (X.val p) (T L) (A^L) (T j) (A^j) (T (L-j)) (A^(L-j))
    (x.val p) (y.val p) (Light.Energy.contract_pow hA _) (hT _) (Light.Energy.contract_pow hA _) (hT _)
    hδ (hdiff le_rfl) (hdiff hjL) (hdiff (Nat.sub_le _ _))
  constructor
  · simpa only [mul_assoc] using hp
  · simpa only [mul_assoc,mul_left_comm ‖Y.val p‖ ‖X.val p‖] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
