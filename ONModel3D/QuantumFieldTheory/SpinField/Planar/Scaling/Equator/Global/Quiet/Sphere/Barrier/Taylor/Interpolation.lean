module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Interpolation.Sequence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Three shared sample points compare neighboring quadratic approximants.
Their constant and linear coefficients converge fast enough to produce
one expansion on a full right neighborhood of zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Filter
open scoped Topology

private theorem quadratic_control {a b c t E : ℝ} (ht : 0 < t)
    (h₁ : |a+b*(t/4)+c*(t/4)^2| ≤ E) (h₂ : |a+b*(t/2)+c*(t/2)^2| ≤ E)
    (h₃ : |a+b*t+c*t^2| ≤ E) :
    |a| ≤ 32*E ∧ |b| * t ≤ 32*E ∧ |c| * t^2 ≤ 32*E := by
  rw [show a+b*(t/4)+c*(t/4)^2 = a+(b*t)/4+(c*t^2)/16 by ring] at h₁
  rw [show a+b*(t/2)+c*(t/2)^2 = a+(b*t)/2+(c*t^2)/4 by ring] at h₂
  obtain ⟨h₁l,h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₂l,h₂u⟩ := abs_le.mp h₂
  obtain ⟨h₃l,h₃u⟩ := abs_le.mp h₃
  have hb : |b*t| ≤ 32*E := abs_le.mpr ⟨
    by linarith only [h₁l,h₁u,h₂l,h₂u,h₃l,h₃u],
    by linarith only [h₁l,h₁u,h₂l,h₂u,h₃l,h₃u]⟩
  have hc : |c*t^2| ≤ 32*E := abs_le.mpr ⟨
    by linarith only [h₁l,h₁u,h₂l,h₂u,h₃l,h₃u],
    by linarith only [h₁l,h₁u,h₂l,h₂u,h₃l,h₃u]⟩
  exact ⟨abs_le.mpr ⟨by linarith only [h₁l,h₁u,h₂l,h₂u,h₃l,h₃u],
    by linarith only [h₁l,h₁u,h₂l,h₂u,h₃l,h₃u]⟩,
    by simpa only [abs_mul,abs_of_pos ht] using hb,
    by simpa only [abs_mul,abs_of_nonneg (sq_nonneg t)] using hc⟩

private theorem interpolation_power {F : ℝ → ℝ} {K : ℝ} {m : ℕ} (hm : 0 < m) (hK : 0 < K)
    (h : ∀ᶠ n : ℕ in atTop, ∃ a b c : ℝ, ∀ s : ℝ, 0 < s →
      s ≤ ((1/2:ℝ)^n)^m → |F s-(a+b*s+c*s^2)| ≤ K*((1/2:ℝ)^n)^(2*m+1)) :
    ∃ a b C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, |F s-(a+b*s)| ≤ C*s^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let r (n : ℕ) := (1/2:ℝ)^(n+N)
  let t (n : ℕ) := (r n)^m
  let η := (1/2:ℝ)^m
  have hη₀ : 0 < η := by positivity
  have hη₁ : η ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr₀ (n : ℕ) : 0 < r n := by positivity
  have hr₁ (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht₀ (n : ℕ) : 0 < t n := by dsimp only [t]; positivity
  have hr_next (n : ℕ) : r (n+1) = (1/2)*r n := by
    dsimp only [r]
    rw [Nat.add_right_comm n 1 N,pow_succ']
  have ht_next (n : ℕ) : t (n+1) = η*t n := by
    simp only [t,hr_next,mul_pow,η]
  have ht_le (n : ℕ) : t (n+1) ≤ t n := by
    rw [ht_next]
    exact mul_le_of_le_one_left (ht₀ n).le hη₁
  have hpoly (n : ℕ) : ∃ a b c : ℝ, ∀ s : ℝ, 0 < s → s ≤ t n →
      |F s-(a+b*s+c*s^2)| ≤ K*(r n)^(2*m+1) := hN (n+N) (by omega)
  choose a b c habc using hpoly
  let D := 64*K/η^2
  have hD : 0 ≤ D := by positivity
  have hD₂ : D*η^2 = 64*K := div_mul_cancel₀ _ (pow_ne_zero _ hη₀.ne')
  have hη₂ : η^2 ≤ η := by rw [pow_two]; exact mul_le_of_le_one_right hη₀.le hη₁
  have hD₁ : 64*K ≤ D*η := hD₂.symm.le.trans (mul_le_mul_of_nonneg_left hη₂ hD)
  have hD₀ : 64*K ≤ D := hD₁.trans (mul_le_of_le_one_right hD hη₁)
  have hstep (n : ℕ) :
      |a (n+1)-a n| ≤ D*(r n)^(2*m+1) ∧ |b (n+1)-b n| ≤ D*(r n)^(m+1) ∧
        |c (n+1)-c n| ≤ D*r n := by
    have hcomp (v : ℝ) (hv : 0 < v) (hv' : v ≤ t (n+1)) :
        |a (n+1)-a n+(b (n+1)-b n)*v+(c (n+1)-c n)*v^2| ≤ 2*K*(r n)^(2*m+1) := by
      have hprev := habc n v hv (hv'.trans (ht_le n))
      have hnext := habc (n+1) v hv hv'
      have hr_le : r (n+1) ≤ r n := by rw [hr_next]; linarith only [(hr₀ n).le]
      have hnext' := hnext.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hr₀ (n+1)).le hr_le _) hK.le)
      rw [show a (n+1)-a n+(b (n+1)-b n)*v+(c (n+1)-c n)*v^2 =
        (F v-(a n+b n*v+c n*v^2)) - (F v-(a (n+1)+b (n+1)*v+c (n+1)*v^2)) by ring]
      exact (abs_sub _ _).trans ((add_le_add hprev hnext').trans_eq (by ring))
    obtain ⟨ha,hb,hc⟩ := quadratic_control (ht₀ (n+1))
      (hcomp _ (by positivity) (div_le_self (ht₀ (n+1)).le (by norm_num)))
      (hcomp _ (by positivity) (div_le_self (ht₀ (n+1)).le (by norm_num)))
      (hcomp _ (ht₀ (n+1)) le_rfl)
    have hmul (E : ℝ) (hE : 64*K ≤ E) : 32*(2*K*(r n)^(2*m+1)) ≤ E*(r n)^(2*m+1) :=
      (show 32*(2*K*(r n)^(2*m+1)) = (64*K)*(r n)^(2*m+1) by ring).le.trans
        (mul_le_mul_of_nonneg_right hE (by positivity))
    refine ⟨ha.trans (hmul D hD₀), ?_, ?_⟩
    · apply le_of_mul_le_mul_right _ (ht₀ (n+1))
      refine (hb.trans (hmul (D*η) hD₁)).trans_eq ?_
      rw [ht_next]
      dsimp only [t]
      rw [show 2*m+1 = (m+1)+m by omega,pow_add]
      ring
    · apply le_of_mul_le_mul_right _ (sq_pos_of_pos (ht₀ (n+1)))
      refine (hc.trans (hmul (D*η^2) hD₂.symm.le)).trans_eq ?_
      rw [ht_next,mul_pow]
      dsimp only [t]
      rw [← pow_mul,show m*2 = 2*m by omega,pow_succ]
      ring
  obtain ⟨A,hA⟩ := dyadic_limit (p := 2*m+1) (N := N) (by omega) hD (fun n => (hstep n).1)
  obtain ⟨B,hB⟩ := dyadic_limit (p := m+1) (N := N) (by omega) hD (fun n => (hstep n).2.1)
  obtain ⟨L,hL⟩ := dyadic_limit (p := 1) (N := N) (by decide) hD
    (fun n => by simpa only [pow_one] using (hstep n).2.2)
  let C := K*(η⁻¹)^2+(2*D)*(η⁻¹)^2+(2*D)*η⁻¹+(|L|+2*D)
  refine ⟨A,B,C,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (ht₀ 0)] with s hs
  obtain ⟨n,hn,hn'⟩ := dyadic_window hm hs.1 (by simpa only [t,r,zero_add] using hs.2)
  change t (n+1) ≤ s at hn
  change s ≤ t n at hn'
  have hts : t n ≤ η⁻¹*s := by
    rw [inv_mul_eq_div,le_div_iff₀' hη₀,← ht_next]
    exact hn
  have hpow₂ : (r n)^(2*m+1) ≤ (η⁻¹)^2*s^2 := by
    rw [pow_succ,show 2*m = m*2 by omega,pow_mul,← mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg (t n)) (hr₁ n)).trans
      (pow_le_pow_left₀ (ht₀ n).le hts 2)
  have hpow₁ : (r n)^(m+1) ≤ η⁻¹*s := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (ht₀ n).le (hr₁ n)).trans hts
  have ha := (hA n).trans (mul_le_mul_of_nonneg_left hpow₂ (by positivity))
  have hb : |(b n-B)*s| ≤ ((2*D)*(η⁻¹*s))*s := by
    rw [abs_mul,abs_of_pos hs.1]
    exact mul_le_mul_of_nonneg_right ((hB n).trans (mul_le_mul_of_nonneg_left hpow₁ (by positivity)))
      hs.1.le
  have hc : |c n*s^2| ≤ (|L|+2*D)*s^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg s)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
    have hh := (hL n).trans (show (2*D)*((1/2:ℝ)^(n+N))^1 ≤ 2*D by
      rw [pow_one]
      exact mul_le_of_le_one_right (by positivity) (hr₁ n))
    simpa only [sub_add_cancel,add_comm (2*D) |L|] using (abs_add_le (c n-L) L).trans
      (add_le_add hh (le_refl |L|))
  have hF := (habc n s hs.1 hn').trans (mul_le_mul_of_nonneg_left hpow₂ hK.le)
  rw [show F s-(A+B*s) =
    (F s-(a n+b n*s+c n*s^2))+(a n-A)+(b n-B)*s+c n*s^2 by ring]
  refine ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
  exact (add_le_add (add_le_add (add_le_add hF ha) hb) hc).trans_eq (by dsimp only [C]; ring)

theorem interpolation {F : ℝ → ℝ} {K : ℝ} (hK : 0 < K)
    (h : ∀ᶠ n : ℕ in atTop, ∃ a b c : ℝ, ∀ s : ℝ, 0 < s →
      s ≤ ((1/2:ℝ)^n)^80 → |F s-(a+b*s+c*s^2)| ≤ K*((1/2:ℝ)^n)^161) :
    ∃ a b C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, |F s-(a+b*s)| ≤ C*s^2 :=
  interpolation_power (m := 80) (by decide) hK h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
end
