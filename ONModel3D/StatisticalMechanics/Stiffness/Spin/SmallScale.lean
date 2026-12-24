module

public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Step

/-! Near zero momentum the three coordinate moves pass to the extended
density. They bound its relative change by the moved fraction, uniformly in
the scale, with an error of the order of the squared momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin

open Filter Set Real
open scoped Topology

variable {f : Momentum → ℝ} {B θ M : ℝ} {k l : Momentum}

theorem sq_le_momentumSq (k : Momentum) (i : Fin 3) : k i ^ 2 ≤ momentumSq k :=
  Finset.single_le_sum (f := fun j => k j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem momentumSq_nonneg (k : Momentum) : 0 ≤ momentumSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mem_zone_of_small (hk : ∀ i, |k i| ≤ 1) : k ∈ zone :=
  ⟨fun i => by linarith [(abs_le.mp (hk i)).1,two_le_pi],
    fun i => by linarith [(abs_le.mp (hk i)).2,two_le_pi]⟩

theorem Profile.extend_near (h : Profile f B) (hB : 0 ≤ B) (hk : ∀ i, |k i| ≤ 1/2)
    (hl : ∀ i, |l i| ≤ 1/2) (hθ : θ ∈ Ioc (0:ℝ) 1) (hM : 0 < M)
    (hm : ∃ i, M ≤ |k i| ∧ M ≤ |l i|) (hd : ∀ j, |k j - l j| ≤ θ ^ 2 * M) :
    extend f k ≤ (1 + θ) ^ 6 * (extend f l + 3 * B) := by
  obtain ⟨i,hki,hli⟩ := hm
  have hk0 : k ≠ 0 := fun e => by simp [e] at hki; linarith
  have hl0 : l ≠ 0 := fun e => by simp [e] at hli; linarith
  refine le_of_tendsto_of_tendsto
    (h.tendsto_extend (mem_zone_of_small fun i => (hk i).trans (by norm_num)) hk0)
    (((h.tendsto_extend (mem_zone_of_small fun i => (hl i).trans (by norm_num)) hl0).add_const
      _).const_mul _) ?_
  filter_upwards [floor_tendsto.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n hn
  refine h.near hB (fun j => ⟨lt_max_of_lt_right (floor_pos n),max_le (hk j) hn⟩)
    (fun j => ⟨lt_max_of_lt_right (floor_pos n),max_le (hl j) hn⟩) hθ hM
    ⟨i,hki.trans (le_max_left _ _),hli.trans (le_max_left _ _)⟩ fun j => ?_
  exact (abs_max_sub_max_le_abs _ _ _).trans ((abs_abs_sub_abs_le _ _).trans (hd j))

/-- Near zero momentum the relative change is small up to a multiple of the
squared momentum itself. -/
theorem Profile.small_scale (h : Profile f B) (hB : 0 ≤ B) (hθ : θ ∈ Ioc (0:ℝ) 1) (h0 : k ≠ 0)
    (hs : momentumSq k ≤ 1/16) (hd : momentumSq (l - k) ≤ θ ^ 4 / 12 * momentumSq k) :
    momentumSq k * |extend f l - extend f k| ≤
      ((1 + θ) ^ 6 - 1) * (36 * π ^ 2 * B) + 192 * B * momentumSq k := by
  obtain ⟨i,hi,htop,hsq⟩ := exists_top k h0
  have hθ2 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.1.le hθ.2
  have hk (j) : |k j| ≤ 1/4 := by
    refine abs_le_of_sq_le_sq ((sq_le_momentumSq k j).trans (hs.trans (by norm_num))) (by norm_num)
  have hdiff (j) : |k j - l j| ≤ θ ^ 2 * (|k i| / 2) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 := (sq_le_momentumSq (l - k) j).trans hd
    have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ θ ^ 4 / 12)
    rw [Pi.sub_apply] at h1
    linarith
  have hdiff' (j) : |k j - l j| ≤ |k i| / 2 :=
    (hdiff j).trans (mul_le_of_le_one_left (by positivity) hθ2)
  have hl (j) : |l j| ≤ 1/2 := by
    have := abs_sub_abs_le_abs_sub (l j) (k j)
    rw [abs_sub_comm] at this
    linarith [hk j,hk i,hdiff' j]
  have hli : |k i| / 2 ≤ |l i| := by linarith [abs_sub_abs_le_abs_sub (k i) (l i),hdiff' i]
  have hl0 : l ≠ 0 := fun e => by simp [e] at hli; linarith
  have hm : ∃ j, |k i| / 2 ≤ |k j| ∧ |k i| / 2 ≤ |l j| := ⟨i,by linarith,hli⟩
  have h1 := h.extend_near hB (fun j => (hk j).trans (by norm_num)) hl hθ (by positivity) hm hdiff
  have h2 := h.extend_near hB hl (fun j => (hk j).trans (by norm_num)) hθ (by positivity)
    (hm.imp fun _ => And.symm) fun j => by rw [abs_sub_comm]; exact hdiff j
  have b1 := h.extend_bound (mem_zone_of_small fun j => (hk j).trans (by norm_num)) h0
  have b2 := h.extend_bound (mem_zone_of_small fun j => (hl j).trans (by norm_num)) hl0
  have hS := momentumSq_nonneg k
  have hSl : momentumSq k ≤ 12 * momentumSq l := by
    have := sq_le_momentumSq l i
    rw [← sq_abs] at this
    nlinarith
  have c1 : momentumSq k * extend f k ≤ 36 * π ^ 2 * B :=
    b1.trans (by nlinarith [mul_nonneg (sq_nonneg π) hB])
  have c2 : momentumSq k * extend f l ≤ 36 * π ^ 2 * B := by
    linarith [mul_le_mul_of_nonneg_right hSl (h.extend_nonneg l)]
  have hr : 1 ≤ (1 + θ) ^ 6 := one_le_pow₀ (by linarith [hθ.1])
  have hr' : (1 + θ) ^ 6 ≤ 64 :=
    (pow_le_pow_left₀ (by linarith [hθ.1]) (by linarith [hθ.2] : 1 + θ ≤ 2) 6).trans (by norm_num)
  have hc := mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ 3 * B * momentumSq k)
  have d1 := mul_le_mul_of_nonneg_left h1 hS
  have d2 := mul_le_mul_of_nonneg_left h2 hS
  have e1 := mul_le_mul_of_nonneg_left c1 (sub_nonneg.mpr hr)
  have e2 := mul_le_mul_of_nonneg_left c2 (sub_nonneg.mpr hr)
  rw [← abs_of_nonneg hS,← abs_mul,abs_of_nonneg hS,abs_le]
  constructor <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin
end
