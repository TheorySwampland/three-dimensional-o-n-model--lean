module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One affine expansion on a long window from quadratic approximations
on successive short ones. The approximation at index n is known for
arguments near r to the power 80 n with r one half. All constants are
independent of the number of windows, so the last index may be finite. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

variable {K D ρ : ℝ} {n₀ n₁ : ℕ}

private theorem control {a b c t E : ℝ} (ht : 0 < t)
    (h₁ : |a+b*(t/4)+c*(t/4)^2| ≤ E) (h₂ : |a+b*(t/2)+c*(t/2)^2| ≤ E)
    (h₃ : |a+b*t+c*t^2| ≤ E) :
    |a| ≤ 32*E ∧ |b| * t ≤ 32*E ∧ |c| * t^2 ≤ 32*E := by
  obtain ⟨l₁,u₁⟩ := abs_le.mp h₁
  obtain ⟨l₂,u₂⟩ := abs_le.mp h₂
  obtain ⟨l₃,u₃⟩ := abs_le.mp h₃
  refine ⟨abs_le.mpr ⟨by nlinarith only [l₁,u₁,l₂,u₂,l₃,u₃],by nlinarith only [l₁,u₁,l₂,u₂,l₃,u₃]⟩,?_,?_⟩
  · rw [← abs_of_pos ht,← abs_mul]
    exact abs_le.mpr ⟨by nlinarith only [l₁,u₁,l₂,u₂,l₃,u₃],by nlinarith only [l₁,u₁,l₂,u₂,l₃,u₃]⟩
  · rw [← abs_of_pos (pow_pos ht 2),← abs_mul]
    exact abs_le.mpr ⟨by nlinarith only [l₁,u₁,l₂,u₂,l₃,u₃],by nlinarith only [l₁,u₁,l₂,u₂,l₃,u₃]⟩

private theorem telescope {g : ℕ → ℝ} (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1/2)
    (h : ∀ n, n₀ ≤ n → n < n₁ → |g (n+1) - g n| ≤ D * ρ^n) {n m : ℕ}
    (hn : n₀ ≤ n) (hm : n ≤ m) (hm' : m ≤ n₁) : |g m - g n| ≤ 2 * D * ρ^n := by
  have hs : |g m - g n| ≤ D * (2*ρ^n - 2*ρ^m) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hx := h m (hn.trans hm) (by omega)
      have hp : 0 ≤ ρ^m := pow_nonneg h₀ m
      calc
        _ ≤ |g (m+1) - g m| + |g m - g n| := abs_sub_le _ _ _
        _ ≤ D * ρ^m + D * (2*ρ^n - 2*ρ^m) := add_le_add hx (ih (by omega))
        _ = D * (2*ρ^n - ρ^m) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hD
          rw [pow_succ]
          nlinarith only [hp,h₁]
  exact hs.trans (by linarith only [mul_nonneg hD (pow_nonneg h₀ m)])

/-- The approximation data on the window of index n. -/
@[expose] def Window (F : ℝ → ℝ) (K : ℝ) (n : ℕ) : Prop :=
  ∃ a b c : ℝ, ∀ s : ℝ, (1/2:ℝ)^(80*n+160) ≤ s → s ≤ (1/2:ℝ)^(80*n) →
    |F s - (a+b*s+c*s^2)| ≤ K * (1/2:ℝ)^(161*n)

private theorem power_step (n k : ℕ) : (1/2:ℝ)^(n+k) * 2^k = (1/2:ℝ)^n := by
  rw [pow_add,mul_assoc,← mul_pow]; norm_num

theorem interpolate (hK : 0 < K) (n₀ : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {F : ℝ → ℝ} {n₁ : ℕ}, n₀ ≤ n₁ →
    (∀ s : ℝ, 0 < s → s ≤ 1 → |F s| ≤ K) → (∀ n, n₀ ≤ n → n ≤ n₁ → Window F K n) →
    ∃ a b : ℝ, |a| ≤ C ∧ |b| ≤ C ∧ ∀ s : ℝ, (1/2:ℝ)^(80*n₁+160) ≤ s → s ≤ 1 →
      |F s - (a+b*s)| ≤ C * s^2 := by
  obtain ⟨Q,hQ⟩ : ∃ Q : ℝ, Q = 2^160 := ⟨_,rfl⟩
  have hq₀ : 0 < Q := by rw [hQ]; positivity
  let A := 64*K
  let B := 64*K*2^80
  let C := 64*K*2^160
  let a₀ := 64*K + 2*A
  let b₀ := 64*K*2^(80*n₀) + 2*B
  let c₀ := 64*K*2^(160*n₀) + 2*C
  let E := K*Q^2 + 2*A*Q^2 + 2*B*Q + c₀
  let H := (K+a₀+b₀)*2^(160*n₀)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hC : 0 < C := by positivity
  have hE : 0 < E := by positivity
  have hH : 0 < H := by positivity
  refine ⟨a₀+b₀+E+H,by positivity,?_⟩
  intro F n₁ hn hF hw
  have hw' (n : ℕ) : ∃ x : ℝ × ℝ × ℝ, n₀ ≤ n → n ≤ n₁ → ∀ s : ℝ, (1/2:ℝ)^(80*n+160) ≤ s →
      s ≤ (1/2:ℝ)^(80*n) → |F s - (x.1+x.2.1*s+x.2.2*s^2)| ≤ K * (1/2:ℝ)^(161*n) := by
    by_cases h : n₀ ≤ n ∧ n ≤ n₁
    · obtain ⟨a,b,c,he⟩ := hw n h.1 h.2
      exact ⟨(a,b,c),fun _ _ => he⟩
    · exact ⟨0,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose x hx using hw'
  have hsmall (n k : ℕ) : (1/2:ℝ)^(n+k) ≤ (1/2:ℝ)^n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n k)
  have hstep (n : ℕ) (h₁ : n₀ ≤ n) (h₂ : n < n₁) :
      |(x (n+1)).1 - (x n).1| ≤ A * ((1/2:ℝ)^161)^n ∧
      |(x (n+1)).2.1 - (x n).2.1| ≤ B * ((1/2:ℝ)^81)^n ∧
      |(x (n+1)).2.2 - (x n).2.2| ≤ C * (1/2:ℝ)^n := by
    let t := (1/2:ℝ)^(80*n+80)
    have ht : 0 < t := by positivity
    have hs (s : ℝ) (hl : (1/2:ℝ)^(80*n+80+2) ≤ s) (hu : s ≤ t) :
        |((x (n+1)).1-(x n).1)+((x (n+1)).2.1-(x n).2.1)*s+((x (n+1)).2.2-(x n).2.2)*s^2| ≤
          2*K*(1/2:ℝ)^(161*n) := by
      have hp := hx n h₁ h₂.le s ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by omega)).trans hl) (hu.trans (hsmall _ 80))
      have hq := hx (n+1) (by omega) (by omega) s ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by omega)).trans hl) (hu.trans_eq (by rw [mul_add,mul_one]))
      have hr : K*(1/2:ℝ)^(161*(n+1)) ≤ K*(1/2:ℝ)^(161*n) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hK.le
      have he := abs_sub_le_iff.mp hp
      have he' := abs_sub_le_iff.mp (hq.trans hr)
      exact abs_le.mpr ⟨by linarith only [he.1,he.2,he'.1,he'.2],
        by linarith only [he.1,he.2,he'.1,he'.2]⟩
    have h₄ : (1/2:ℝ)^(80*n+80+2) = t/4 := by rw [pow_add _ _ 2]; norm_num [t]; ring
    obtain ⟨ha,hb,hc⟩ := control ht (hs (t/4) h₄.le (by linarith only [ht]))
      (hs (t/2) (by rw [h₄]; linarith only [ht]) (by linarith only [ht]))
      (hs t (by rw [h₄]; linarith only [ht]) le_rfl)
    refine ⟨ha.trans_eq (by rw [← pow_mul]; ring),?_,?_⟩
    · refine le_of_mul_le_mul_right (hb.trans_eq ?_) ht
      have he : (1/2:ℝ)^(161*n) = ((1/2:ℝ)^81)^n * t * 2^80 := by
        rw [mul_assoc,power_step,← pow_mul,← pow_add]
        congr 1
        ring
      rw [he]
      dsimp only [B]
      ring
    · refine le_of_mul_le_mul_right (hc.trans_eq ?_) (pow_pos ht 2)
      have he : (1/2:ℝ)^(161*n) = (1/2:ℝ)^n * t^2 * 2^160 := by
        have hq : t^2 = (1/2:ℝ)^(160*n+160) := by rw [← pow_mul]; congr 1; ring
        rw [hq,mul_assoc,power_step,← pow_add]
        congr 1
        ring
      rw [he]
      dsimp only [C]
      ring
  have hfirst : |(x n₀).1| ≤ 64*K ∧ |(x n₀).2.1| ≤ 64*K*2^(80*n₀) ∧
      |(x n₀).2.2| ≤ 64*K*2^(160*n₀) := by
    let t := (1/2:ℝ)^(80*n₀)
    have ht : 0 < t := by positivity
    have ht₁ : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h₄ : (1/2:ℝ)^(80*n₀+2) = t/4 := by rw [pow_add]; norm_num [t]; ring
    have hs (s : ℝ) (hl : t/4 ≤ s) (hu : s ≤ t) :
        |(x n₀).1+(x n₀).2.1*s+(x n₀).2.2*s^2| ≤ 2*K := by
      have hp := (hx n₀ le_rfl hn s ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by omega)).trans (h₄.le.trans hl)) hu).trans
          (mul_le_of_le_one_right hK.le (pow_le_one₀ (by norm_num) (by norm_num)))
      have hq := abs_le.mp (hF s (by linarith only [ht,hl]) (hu.trans ht₁))
      have he := abs_sub_le_iff.mp hp
      exact abs_le.mpr ⟨by linarith only [he.1,he.2,hq.1,hq.2],by linarith only [he.1,he.2,hq.1,hq.2]⟩
    obtain ⟨ha,hb,hc⟩ := control ht (hs (t/4) le_rfl (by linarith only [ht]))
      (hs (t/2) (by linarith only [ht]) (by linarith only [ht])) (hs t (by linarith only [ht]) le_rfl)
    have hi : t * 2^(80*n₀) = 1 := by rw [← mul_pow]; norm_num
    refine ⟨ha.trans_eq (by ring),?_,?_⟩
    · refine le_of_mul_le_mul_right (hb.trans_eq ?_) ht
      rw [mul_assoc (64*K),mul_comm _ t,hi]
      ring
    · refine le_of_mul_le_mul_right (hc.trans_eq ?_) (pow_pos ht 2)
      rw [mul_assoc (64*K),show 160*n₀ = 80*n₀*2 by ring,pow_mul,← mul_pow,mul_comm _ t,hi]
      ring
  have ha (n : ℕ) (h₁ : n₀ ≤ n) (h₂ : n ≤ n₁) : |(x n₁).1-(x n).1| ≤ 2*A*((1/2:ℝ)^161)^n :=
    telescope (g := fun n => (x n).1) hA.le (by positivity) (by norm_num)
      (fun n h h' => (hstep n h h').1) h₁ h₂ le_rfl
  have hb (n : ℕ) (h₁ : n₀ ≤ n) (h₂ : n ≤ n₁) : |(x n₁).2.1-(x n).2.1| ≤ 2*B*((1/2:ℝ)^81)^n :=
    telescope (g := fun n => (x n).2.1) hB.le (by positivity) (by norm_num)
      (fun n h h' => (hstep n h h').2.1) h₁ h₂ le_rfl
  have hc (n : ℕ) (h₁ : n₀ ≤ n) (h₂ : n ≤ n₁) : |(x n).2.2| ≤ c₀ := by
    have h := telescope (g := fun n => (x n).2.2) hC.le (by positivity) le_rfl
      (fun n h h' => (hstep n h h').2.2) le_rfl h₁ h₂
    have hq := h.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num) : (1/2:ℝ)^n₀ ≤ 1))
    calc
      _ ≤ |(x n).2.2 - (x n₀).2.2| + |(x n₀).2.2| := by
        simpa using abs_add_le ((x n).2.2 - (x n₀).2.2) (x n₀).2.2
      _ ≤ _ := (add_le_add hq hfirst.2.2).trans_eq (by dsimp only [c₀]; ring)
  have ha₀ : |(x n₁).1| ≤ a₀ := by
    have hq := (ha n₀ le_rfl hn).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (by norm_num)))
    calc
      _ ≤ |(x n₁).1 - (x n₀).1| + |(x n₀).1| := by
        simpa using abs_add_le ((x n₁).1 - (x n₀).1) (x n₀).1
      _ ≤ _ := (add_le_add hq hfirst.1).trans_eq (by dsimp only [a₀]; ring)
  have hb₀ : |(x n₁).2.1| ≤ b₀ := by
    have hq := (hb n₀ le_rfl hn).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (by norm_num)))
    calc
      _ ≤ |(x n₁).2.1 - (x n₀).2.1| + |(x n₀).2.1| := by
        simpa using abs_add_le ((x n₁).2.1 - (x n₀).2.1) (x n₀).2.1
      _ ≤ _ := (add_le_add hq hfirst.2.1).trans_eq (by dsimp only [b₀]; ring)
  have hpos₁ : 0 < a₀ := by positivity
  have hpos₂ : 0 < b₀ := by positivity
  refine ⟨(x n₁).1,(x n₁).2.1,ha₀.trans (by linarith only [hpos₂,hE,hH]),
    hb₀.trans (by linarith only [hpos₁,hE,hH]),?_⟩
  intro s hl hu
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hl
  rcases le_or_gt s ((1/2:ℝ)^(80*n₀)) with h | h
  · let n := Nat.findGreatest (fun n => s ≤ (1/2:ℝ)^(80*n)) n₁
    have h₁ : n₀ ≤ n := Nat.le_findGreatest hn h
    have h₂ : n ≤ n₁ := Nat.findGreatest_le n₁
    have h₃ : s ≤ (1/2:ℝ)^(80*n) := Nat.findGreatest_spec (P := fun n => s ≤ (1/2:ℝ)^(80*n)) hn h
    have h₄ : (1/2:ℝ)^(80*n+160) ≤ s := by
      rcases h₂.lt_or_eq with he | he
      · have hq : ¬ s ≤ (1/2:ℝ)^(80*(n+1)) :=
          Nat.findGreatest_is_greatest (P := fun n => s ≤ (1/2:ℝ)^(80*n)) (Nat.lt_succ_self n) he
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans (not_le.mp hq).le
      · rwa [he]
    have hr : (1/2:ℝ)^(80*n) ≤ Q * s := by
      rw [← power_step (80*n) 160,mul_comm,← hQ]
      exact mul_le_mul_of_nonneg_left h₄ (by positivity)
    have hr₂ : (1/2:ℝ)^(161*n) ≤ Q^2 * s^2 := by
      refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 80*n*2 ≤ 161*n)).trans ?_
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hr 2).trans_eq (mul_pow ..)
    have hx₁ := hx n h₁ h₂ s h₄ h₃
    have hx₂ := ha n h₁ h₂
    have hx₃ := mul_le_mul_of_nonneg_right (hb n h₁ h₂) hs.le
    have hx₄ := mul_le_mul_of_nonneg_right (hc n h₁ h₂) (sq_nonneg s)
    rw [← abs_of_pos hs,← abs_mul,abs_of_pos hs] at hx₃
    rw [← abs_of_nonneg (sq_nonneg s),← abs_mul,abs_of_nonneg (sq_nonneg s)] at hx₄
    have hy₁ := mul_le_mul_of_nonneg_left hr₂ hK.le
    have hy₂ : 2*A*((1/2:ℝ)^161)^n ≤ 2*A*(Q^2*s^2) := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left hr₂ (by positivity)
    have hy₃ : 2*B*((1/2:ℝ)^81)^n*s ≤ 2*B*(Q*s)*s := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hr) (by positivity)) hs.le
    calc
      _ = |(F s - ((x n).1+(x n).2.1*s+(x n).2.2*s^2)) - ((x n₁).1-(x n).1) -
          ((x n₁).2.1-(x n).2.1)*s + (x n).2.2*s^2| := by ring_nf
      _ ≤ |F s - ((x n).1+(x n).2.1*s+(x n).2.2*s^2)| + |(x n₁).1-(x n).1| +
          |((x n₁).2.1-(x n).2.1)*s| + |(x n).2.2*s^2| :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ ≤ E*s^2 := by
        dsimp only [E]
        linarith only [hx₁,hx₂,hx₃,hx₄,hy₁,hy₂,hy₃]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hpos₁,hpos₂,hH]) (sq_nonneg s)
  · have hr : 1 ≤ 2^(160*n₀) * s^2 := by
      have hq := pow_le_pow_left₀ (by positivity) h.le 2
      rw [← pow_mul,show 80*n₀*2 = 160*n₀ by ring] at hq
      calc
        (1:ℝ) = 2^(160*n₀) * (1/2:ℝ)^(160*n₀) := by rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
    have hq : |(x n₁).2.1*s| ≤ b₀ := by
      rw [abs_mul,abs_of_pos hs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hb₀
    calc
      _ ≤ |F s| + (|(x n₁).1| + |(x n₁).2.1*s|) :=
        (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ (K+a₀+b₀)*1 := by linarith only [hF s hs hu,ha₀,hq]
      _ ≤ (K+a₀+b₀)*(2^(160*n₀)*s^2) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = H*s^2 := by dsimp only [H]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hpos₁,hpos₂,hE]) (sq_nonneg s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
