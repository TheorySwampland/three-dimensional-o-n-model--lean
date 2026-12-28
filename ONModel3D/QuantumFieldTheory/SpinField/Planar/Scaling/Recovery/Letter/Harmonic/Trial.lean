module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Coin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Variance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Repeated private bits give a finite-valued estimate of a
bounded vector. Its expected error is uniform on a prescribed
ball, including coordinates not used by the original reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Harmonic

open UniqueCFT.Report (Law)
open Layer.Match
open Tag (sign abs_sign)

def gain : Tag.Gain := ⟨1/4,by norm_num,by norm_num⟩

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {t d R : ℝ}

def bits (t : ℝ) (x : I → ℝ) := Law.array fun i => gain.coin (t * x i)

def trial (n : ℕ) (t : ℝ) (x : I → ℝ) := Law.array (fun _ : Fin n => bits t x)

def weight (n : ℕ) (t : ℝ) (_ : Fin n) := 4 / (n * t)

def estimate (t : ℝ) (y : Fin n → I → Bool) (i : I) :=
  Draw.sample (fun a => sign (a i)) (weight n t) y

theorem bits_mean (t : ℝ) (x : I → ℝ) (i : I) :
    (bits t x).mean (fun w => sign (w i)) = gain.val * Real.sin (t * x i) := by
  let f (j : I) (b : Bool) := if j = i then sign b else 1
  have h : (fun w : I → Bool => sign (w i)) = fun w => ∏ j, f j (w j) := by
    funext w
    simp [f]
  rw [h,bits,Law.array_factor,Fintype.prod_eq_single i]
  · simpa only [f,ite_true] using gain.coin_mean (t * x i)
  exact fun j hj => by simp [f,hj]

theorem expected (hn : 0 < n) (ht : 0 < t) (x : I → ℝ) (i : I) :
    Draw.expected (fun _ : Fin n => bits t x) (fun a => sign (a i)) (weight n t) =
      Real.sin (t * x i) / t := by
  simp only [Draw.expected,bits_mean,weight,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,gain]
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
  field_simp

theorem dispersion (hn : 0 < n) (ht : 0 < t) (hd : 0 < d)
    (hu : 64 / (d * t)^2 ≤ (n:ℝ)) (x : I → ℝ) (i : I) :
    (trial n t x).mean (fun y => |estimate t y i - Real.sin (t * x i) / t|) ≤ d := by
  have h := Draw.variance (fun _ : Fin n => bits t x) (fun a => sign (a i))
    (weight n t) (fun a => (abs_sign _).le)
  rw [expected hn ht] at h
  let f (y : Fin n → I → Bool) := estimate t y i - Real.sin (t*x i)/t
  have hs := (trial n t x).mean_mono (f := fun y => 2*d*|f y|)
    (g := fun y => f y ^ 2 + d^2)
    (fun y => by linarith only [sq_abs (f y),sq_nonneg (|f y| - d)])
  rw [Law.mean_const_mul,Law.mean_add,Law.mean_const] at hs
  suffices hg : (trial n t x).mean (fun y => f y ^ 2) ≤ d^2 by
    change (trial n t x).mean (fun y => |f y|) ≤ d
    apply (mul_le_mul_iff_right₀ hd).mp
    linarith only [hg,hs]
  refine h.trans ?_
  simp only [weight,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
  rw [div_le_iff₀ (by positivity)] at hu
  field_simp
  linarith only [hu]

private theorem bias (ht : 0 < t) (ht' : t ≤ 1) (hd : t * R^3 ≤ d)
    {x : ℝ} (hx : |x| ≤ R) : |Real.sin (t*x)/t - x| ≤ d := by
  rw [abs_sub_comm,show x - Real.sin (t*x)/t = (t*x-Real.sin (t*x))/t by
    rw [sub_div,mul_div_cancel_left₀ _ ht.ne'],abs_div,abs_of_pos ht,div_le_iff₀ ht]
  refine (Real.abs_sub_sin_le _).trans ?_
  rw [abs_mul,abs_of_pos ht,mul_pow]
  have hx' : |x|^3 ≤ R^3 := pow_le_pow_left₀ (abs_nonneg _) hx 3
  have hr := (abs_nonneg x).trans hx
  linarith only [mul_le_mul_of_nonneg_right hd ht.le,
    mul_le_mul_of_nonneg_left hx' (pow_nonneg ht.le 3),
    mul_le_mul_of_nonneg_left ht' (show 0 ≤ t^2 * R^3 by positivity),
    show 0 ≤ t^2 * R^3 by positivity]

theorem accuracy (hR : 0 < R) (hd : 0 < d) :
    ∃ (n : ℕ) (t : ℝ), 0 < n ∧ 0 < t ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (x : I → ℝ), ‖x‖ ≤ R →
        ∀ i, (trial n t x).mean (fun y => |estimate t y i - x i|) ≤ d := by
  let t := min 1 (d/2 / R^3)
  have ht : 0 < t := by unfold t; positivity
  have hl : t * R^3 ≤ d/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨n,hn⟩ := exists_nat_gt (64 / (d/2 * t)^2)
  have hp : 0 < n := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < 64 / (d/2 * t)^2).trans hn)
  refine ⟨n,t,hp,ht,?_⟩
  intro J _ _ x hx i
  have hh := dispersion hp ht (half_pos hd) hn.le x i
  have hu := bias ht (min_le_left _ _) hl
    ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x i).trans hx))
  refine ((trial n t x).mean_mono
    (fun y => abs_sub_le (estimate t y i) (Real.sin (t * x i)/t) (x i))).trans ?_
  rw [Law.mean_add,Law.mean_const]
  exact (add_le_add hh hu).trans_eq (add_halves _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Harmonic
end
