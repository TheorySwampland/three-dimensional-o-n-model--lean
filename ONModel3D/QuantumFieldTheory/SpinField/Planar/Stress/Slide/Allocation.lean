module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Uniform

/-!
# Taylor-size coefficients for one transverse motion

Allocate the available normal distance equally among the requested
unit differences. The allocation may depend on the order. This gives
the factorial-scale control of every Gregory–Newton coefficient.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState translate
  shift incr shift_zero shift_shift shift_sub shift_incr)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i k : Fin 3}
  {h l : ℤ} {X Y : Observable} {C : ℝ} {m R : ℕ}

private theorem allocation (hm : m ≤ 2*R) :
    ∃ d : ℕ, 1 ≤ d ∧ m * d ≤ 2*R ∧
      ((1 : ℝ) / (16 * d))^m ≤ ((m : ℝ) / (16 * R))^m := by
  by_cases hz : m = 0
  · exact ⟨1,le_rfl,by simp [hz]⟩
  have h₀ := Nat.pos_of_ne_zero hz
  let d := 2*R / m
  have hd : 0 < d := Nat.div_pos hm h₀
  have hR : 0 < R := by omega
  refine ⟨d,hd,Nat.mul_div_le _ _,pow_le_pow_left₀ (by positivity) ?_ m⟩
  have he : 2*R < m * (d+1) := Nat.lt_mul_div_succ _ h₀
  have hg : R ≤ m*d := by
    have := Nat.mul_le_mul_left m (show 1 ≤ d from hd)
    rw [Nat.mul_add,Nat.mul_one] at he
    omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show (R : ℝ) ≤ m * (d : ℝ) by exact_mod_cast hg]

private theorem unit_moment (hr : IsReflectionPositiveState ν.toMeasure)
    (hik : i ≠ k) (hY : Local (upper i h) Y)
    (hy : pair ν i h Y Y ≤ C) {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    moment ν i h (ratioCost * d) (Pi.single k 1) Y m ≤
      (((1 : ℝ) / (16 * d))^m)^2 * C := by
  induction m with
  | zero => simpa [moment] using hy
  | succ m ih =>
    let a : Site := Pi.single k 1
    let p := ratioCost * d
    have ha : a i = 0 := by simp [a,hik]
    have hZ : Local (upper i (h - m * (p : ℤ))) ((incr a)^[m] Y) :=
      (hY.difference ha m).mono fun _ hx => (show h - m * (p : ℤ) ≤ h from sub_le_self _ (by unfold p; positivity)).trans hx
    have hg := gradient hr hik hZ (by decide : 0 < 1) hd (le_refl (ratioCost * d))
    simp only [Nat.cast_one] at hg
    unfold moment at ih ⊢
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,← sub_sub]
    refine hg.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
    rw [pow_succ' (1 / (16 * (d : ℝ))) m,mul_pow,mul_assoc]

theorem coefficient (hr : IsReflectionPositiveState ν.toMeasure)
    (hik : i ≠ k) (hX : Local (lower i l) X) (hY : Local (upper i h) Y)
    (hC : 0 ≤ C) (hx : pair ν i l X X ≤ C) (hy : pair ν i h Y Y ≤ C)
    (hgap : l + (ratioCost * (2*R) : ℕ) ≤ h) (hm : m ≤ 2*R) :
    |(fwdDiff 1)^[m] (fun j => correlation ν k X Y j) 0| ≤
      C * ((m : ℝ) / (16 * R))^m := by
  obtain ⟨d,hd,hbudget,he⟩ := allocation hm
  let a : Site := Pi.single k 1
  let p : ℤ := ratioCost * (d : ℤ)
  have ha : a i = 0 := by simp [a,hik]
  have hs : (fun j => correlation ν k X Y j) =
      (fun j : ℕ => raw ν (shift (j • a) Y) X) := by
    funext j
    rw [correlation,raw_comm]
    have h : j • a = Pi.single k (j : ℤ) := by
      simpa only [natCast_zsmul,Normal.axis_v,a] using axis_step k j
    rw [h]
  rw [hs,raw_iterate ν hY.1 hX.1,raw_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hC)
  have hhl : l ≤ h - m * p := by
    rw [le_sub_iff_add_le]
    refine le_trans ?_ hgap
    have h₁ : m * p ≤ (↑(ratioCost * (2*R)) : ℤ) := by
      unfold p
      rw [mul_left_comm]
      exact_mod_cast Nat.mul_le_mul_left ratioCost hbudget
    exact add_le_add le_rfl h₁
  have hqh : h - m * p ≤ h := sub_le_self _ (by unfold p; positivity)
  have hZ := hY.difference ha m
  have hZ' := hZ.mono (show upper i h ⊆ upper i (h - m * p) from fun _ hx => hqh.trans hx)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  have hb := unit_moment hr hik hY hy hd m
  unfold moment at hb
  rw [Nat.cast_mul] at hb
  exact (pair_sq_le hr hhl hX hZ').trans
    ((mul_le_mul hx hb (hZ.nonneg hr hqh) hC).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
