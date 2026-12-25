module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Test
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Newton
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Mean

/-! The Laplacian of the regularized Newton kernel is an approximate point
mass. Differences over half the distance to the origin, first norms of the
inverse distance and the averaged value of a kernel at one site,
arrival/radial.md, section 将径向量换成轴值和横向通量. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

open Infrared (step)

theorem path_decay {f : Site → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x k, |f (x + step k) - f x| ≤ C / (1 + rad x : ℝ)^2) {y z : Site}
    (hz : 2 * rad z ≤ rad y) : |f (y + z) - f y| ≤ 12 * C * rad z / (1 + rad y : ℝ)^2 := by
  have h := path (f := f) (y := y) (r := rad z) (b := 4 * C / (1 + rad y : ℝ)^2) (by positivity)
    (fun w k hw => by
      refine (hf w k).trans ?_
      have h1 : rad y ≤ rad w + rad z := by
        have := rad_add_le w (y - w)
        rw [add_sub_cancel, ← rad_neg (y - w), neg_sub] at this
        omega
      have h2 : (1 + rad y : ℝ) ≤ 2 * (1 + rad w) := by
        exact_mod_cast (by omega : 1 + rad y ≤ 2 * (1 + rad w))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      nlinarith [mul_le_mul_of_nonneg_left h3 hC]) z le_rfl
  refine h.trans_eq ?_
  ring

theorem one_add_rad_le (x y : Site) : (1 + rad x : ℝ) ≤ (1 + rad y) * (1 + rad (x - y)) := by
  have h : rad x ≤ rad y + rad (x - y) := by simpa using rad_add_le y (x - y)
  have h' : (rad x : ℝ) ≤ rad y + rad (x - y) := by exact_mod_cast h
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (rad y)) (Nat.cast_nonneg (α := ℝ) (rad (x-y)))]

theorem inverse_box (n : ℕ) : ∑ x ∈ box (2^n), 1 / (1 + rad x : ℝ) ≤ 125 * 4^n := by
  classical
  induction n with
  | zero =>
    refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => ?_).trans ?_
    · rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (rad x)]
    · rw [nsmul_eq_mul, card_box]
      norm_num
  | succ n ih =>
    rw [← Finset.sum_filter_add_sum_filter_not (box (2^(n+1))) (· ∈ box (2^n))]
    have h1 : ∑ x ∈ box (2^(n+1)) with x ∈ box (2^n), 1 / (1 + rad x : ℝ) ≤ 125 * 4^n := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2)
        fun x _ _ => by positivity).trans ih
    have h2 : ∑ x ∈ box (2^(n+1)) with x ∉ box (2^n), 1 / (1 + rad x : ℝ) ≤ 125 * 4^n := by
      refine (Finset.sum_le_card_nsmul _ _ (1/2^n) fun x hx => ?_).trans ?_
      · have h3 := (Finset.mem_filter.mp hx).2
        rw [mem_box_iff, not_le] at h3
        have h4 : (2:ℝ)^n < rad x := by exact_mod_cast h3
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      · have h3 : (((box (2^(n+1))).filter fun x => x ∉ box (2^n)).card : ℝ) ≤ 125 * 8^n := by
          refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
          rw [card_box]
          push_cast
          have h2 : (1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
          calc (2*(2:ℝ)^(n+1)+1)^3 ≤ (5*2^n)^3 := by
                refine pow_le_pow_left₀ (by positivity) ?_ 3
                rw [pow_succ]
                linarith
            _ = 125 * 8^n := by
                rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul]
                norm_num
        rw [nsmul_eq_mul]
        calc _ ≤ 125 * 8^n * (1/2^n : ℝ) := mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = 125 * 4^n := by
            rw [show (8:ℝ) = 4*2 by norm_num, mul_pow]
            field_simp
    have h3 : (4:ℝ)^(n+1) = 4 * 4^n := pow_succ' _ _
    linarith [pow_pos (by norm_num : (0:ℝ) < 4) n]

theorem inverse_shift {S : Finset Site} {n : ℕ} (hS : (S.card : ℝ) ≤ 125 * 8^n) (y : Site) :
    ∑ x ∈ S, 1 / (1 + rad (x - y) : ℝ) ≤ 250 * 4^n := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not S fun x => x - y ∈ box (2^n)]
  have h1 : ∑ x ∈ S with x - y ∈ box (2^n), 1 / (1 + rad (x - y) : ℝ) ≤ 125 * 4^n := by
    rw [← Finset.sum_image (f := fun z => 1 / (1 + rad z : ℝ)) (g := fun x => x - y)
      fun _ _ _ _ he => sub_left_injective he]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
      fun x _ _ => by positivity).trans (inverse_box n)
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hx).2
  have h2 : ∑ x ∈ S with x - y ∉ box (2^n), 1 / (1 + rad (x - y) : ℝ) ≤ 125 * 4^n := by
    refine (Finset.sum_le_card_nsmul _ _ (1/2^n) fun x hx => ?_).trans ?_
    · have h3 := (Finset.mem_filter.mp hx).2
      rw [mem_box_iff, not_le] at h3
      have h4 : (2:ℝ)^n < rad (x - y) := by exact_mod_cast h3
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · rw [nsmul_eq_mul]
      have h3 : ((S.filter fun x => x - y ∉ box (2^n)).card : ℝ) ≤ 125 * 8^n :=
        le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hS
      calc _ ≤ 125 * 8^n * (1/2^n : ℝ) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 125 * 4^n := by
          rw [show (8:ℝ) = 4*2 by norm_num, mul_pow]
          field_simp
  linarith

/-- The total mass of `lap newton`, `4 π` in the continuum normalization. -/
def mass : ℝ := ∑' x, lap newton x

theorem summable_shell {f : Site → ℝ} {b : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (hb : Summable b)
    (h : ∀ n, ∑ x ∈ shell n, f x ≤ b n) : Summable f := by
  classical
  have h1 := (shell_sum (f := Function.update f 0 0) (fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · simpa [hx] using hf x) (by simp) hb fun n => by
      refine le_trans (Finset.sum_le_sum fun x _ => ?_) (h n)
      rcases eq_or_ne x 0 with rfl | hx
      · simpa using hf 0
      · simp [hx]).1
  refine (h1.add (summable_of_ne_finset_zero (s := {0}) (f := Pi.single 0 (f 0))
    fun x hx => by simp [Finset.notMem_singleton.mp hx])).congr fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx <;> simp [*]

theorem sum_shell_lap_newton (n : ℕ) (x : Site) (hx : x ∈ shell n) :
    lap newton x ≤ 54400 / 32^n := by
  refine (lap_newton_le x).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
  have h : (2:ℝ)^n ≤ 1 + rad x := by
    have : (2:ℝ)^n ≤ rad x := by exact_mod_cast (mem_shell.mp hx).1
    linarith
  calc (32:ℝ)^n = (2^n)^5 := by rw [← pow_mul, mul_comm n 5, pow_mul]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h 5

theorem summable_lap_newton : Summable (lap newton) := by
  refine summable_shell lap_newton_nonneg
    ((summable_geometric_of_lt_one (r := 1/4) (by norm_num) (by norm_num)).mul_left (125*54400))
    fun n => ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun x hx => sum_shell_lap_newton n x hx).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_shell n) (by positivity)).trans_eq ?_
  rw [show (32:ℝ) = 8*4 by norm_num, mul_pow, one_div, inv_pow]
  field_simp

theorem mass_pos : 0 < mass :=
  summable_lap_newton.tsum_pos lap_newton_nonneg 0 (lap_newton_pos 0)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
