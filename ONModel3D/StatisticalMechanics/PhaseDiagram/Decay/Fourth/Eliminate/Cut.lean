module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Cover
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Parity

/-! A Laplacian and two separated small bumps: only the parts near the two bumps
contribute, and their contribution is of lower order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace Finset Filter
open scoped ContDiff Laplacian Topology
open Propagate (slope)

variable {S : Form} {ρ f g q χ : Space → ℝ}

/-- The Laplacian of the product with a cutoff of size `s⁻¹` is of order `s²`. -/
theorem laplace_cut (hf : Smooth f) (hχ : Smooth χ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s →
    ∀ a x : Space, |(Δ fun y => f y * χ (s • y - a)) x| ≤ C * s^2 := by
  obtain ⟨A,pA,hA⟩ := hf.exists_bound
  obtain ⟨B,pB,hB⟩ := hf.laplacian.exists_bound
  obtain ⟨A',pA',hA'⟩ := hχ.exists_bound
  obtain ⟨B',pB',hB'⟩ := hχ.laplacian.exists_bound
  choose D pD hD using fun i => (hf.slope i).exists_bound
  choose D' pD' hD' using fun i => (hχ.slope i).exists_bound
  have pS : 0 ≤ ∑ i, D i * D' i := sum_nonneg fun i _ => mul_nonneg (pD i) (pD' i)
  refine ⟨A*B' + 2 * ∑ i, D i * D' i + A' * B,by positivity,fun s hs a x => ?_⟩
  have p0 : 0 ≤ s := by linarith
  have hs2 : 1 ≤ s^2 := one_le_pow₀ hs
  have hs1 : s ≤ s^2 := by nlinarith
  have hc : ContDiff ℝ ∞ fun y => χ (s • y - a) :=
    hχ.smooth.comp ((contDiff_const_smul s).sub contDiff_const)
  rw [Propagate.laplace_mul hf.smooth hc,Propagate.laplace_affine hχ.smooth]
  simp only [Propagate.slope_affine hχ.smooth]
  have h1 : |f x * (s^2 * (Δ χ) (s • x - a))| ≤ A * (s^2 * B') := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul (hA x) (mul_le_mul_of_nonneg_left (hB' _) (sq_nonneg s)) (by positivity) pA
  have h2 : |χ (s • x - a) * (Δ f) x| ≤ A' * (B * s^2) := by
    rw [abs_mul]
    exact mul_le_mul (hA' _) ((hB x).trans (le_mul_of_one_le_right pB hs2)) (abs_nonneg _) pA'
  have h3 : |∑ i, slope f i x * (s * slope χ i (s • x - a))| ≤ (∑ i, D i * D' i) * s^2 := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_mul,abs_of_nonneg p0]
    exact (mul_le_mul (hD i x) (mul_le_mul hs1 (hD' i _) (abs_nonneg _) (sq_nonneg s))
      (by positivity) (pD i)).trans_eq (by ring)
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul 2,abs_two]
  linarith

/-- The part of `q` near a dyadic point. -/
def part (χ q : Space → ℝ) (n : ℕ) (i : Fin 3 → ℤ) (x : Space) : ℝ :=
  q x * χ ((2:ℝ)^n • x - (2:ℝ)^n • dyadic n i)

theorem part_smooth (hq : Smooth q) (hχ : Smooth χ) (n : ℕ) (i : Fin 3 → ℤ) :
    Smooth (part χ q n i) :=
  ⟨hq.smooth.mul (hχ.affine (by positivity) _).smooth,hq.compact.mul_right⟩

theorem scaled_norm (n : ℕ) (x d : Space) :
    ‖(2:ℝ)^n • x - (2:ℝ)^n • d‖ * (1/2)^n = ‖x - d‖ := by
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),mul_right_comm,← mul_pow]
  norm_num

theorem sqrt_power {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (n : ℕ) :
    √(C * (t^2)^n) = √C * t^n := by
  rw [Real.sqrt_mul hC,pow_right_comm,Real.sqrt_sq (by positivity)]

/-- The part near one of the bumps is of lower order. -/
theorem part_small (hS : Homogeneous S) (hs : Separate S) (hρ : Seed ρ) (hq : Smooth q)
    (hg : Window g) (pg : ∀ x, 0 ≤ g x) (hχ : Core 8 χ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ n, m ≤ n → ∀ i j : Fin 3 → ℤ, ‖dyadic n i‖ ≤ 8 → ‖dyadic n j‖ ≤ 8 →
      δ ≤ ‖dyadic n i - dyadic n j‖ →
        |S (Δ (part χ q n i)) g (tile ρ n i) (tile ρ n j)| ≤ ε * (1/64)^n := by
  obtain ⟨D,pD,hD⟩ := laplace_cut hq hχ.smooth
  obtain ⟨C,m,pC,hC⟩ := exists_hat_far hS hs hρ hδ
  obtain ⟨B,pB,hB⟩ := exists_tile_bound hS hs hρ
  obtain ⟨R,M,pR,pM,hM⟩ := hg.exists_disk
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt R (show (1:ℝ) < 2 by norm_num)
  have h2k : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hM := hM (8*2^k) (by linarith)
  set c := S (disk 8) (disk 8) ρ ρ
  have wρ := hρ.smooth.window
  have pc : 0 ≤ c := hS.nonneg _ _ _ (disk_window 8) wρ wρ hρ.nonneg hρ.nonneg
  set E := B * M^2 * 16^k
  have pE : 0 ≤ E := by positivity
  set L := D^2 * (√c * √C)
  have pL : 0 ≤ L := by positivity
  obtain ⟨m',hm'⟩ := exists_pow_lt_of_lt_one (show 0 < ε^2/(L*E+1) by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨max m m',fun n hn i j hi hj hij => ?_⟩
  have h2n : (0:ℝ) < 2^n := by positivity
  have wt (l : Fin 3 → ℤ) : Window (tile ρ n l) := (tile_smooth hρ.smooth n l).window
  have pt (l : Fin 3 → ℤ) := tile_nonneg hρ n l
  have sp := part_smooth hq hχ.smooth n i
  have hb : ∀ x, |(Δ (part χ q n i)) x| ≤ D * (2^n)^2 * hat n i x := fun x => by
    by_cases hx : ‖(2:ℝ)^n • (x - dyadic n i)‖ ≤ 8
    · have h1 : hat n i x = 1 := by
        simp only [hat,zoom,sub_zero]; exact disk_one hx
      rw [h1,mul_one]
      exact hD _ (one_le_pow₀ (by norm_num)) _ x
    · rw [laplacian_support,abs_zero]
      · exact mul_nonneg (by positivity) (disk_nonneg _ _)
      · intro h
        have h1 : tsupport (part χ q n i) ⊆ {x | ‖(2:ℝ)^n • (x - dyadic n i)‖ ≤ 8} :=
          closure_minimal (fun y hy => by
            have := hχ.inside _ (right_ne_zero_of_mul hy)
            rwa [← smul_sub] at this)
            (isClosed_le (by fun_prop) continuous_const)
        exact hx (h1 h)
  have h16 : ((2:ℝ)^n)^2 = 4^n := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have x1 : S (Δ (part χ q n i)) (Δ (part χ q n i)) (tile ρ n i) (tile ρ n j) ≤
      L * (1/128)^n := by
    refine (le_abs_self _).trans ((pair_cauchy_scale hS.toPositive (by positivity)
      (hat_window n i) (wt i) (wt j) hb).trans ?_)
    have e1 : √(S (hat n i) (hat n i) (tile ρ n i) (tile ρ n i)) = √c * (1/32)^n := by
      rw [hat_self hS hρ.smooth,mul_comm,show (1:ℝ)/1024 = (1/32)^2 by norm_num,
        sqrt_power pc (by norm_num)]
    have e2 : √(S (hat n i) (hat n i) (tile ρ n j) (tile ρ n j)) ≤ √C * (1/64)^n := by
      rw [← sqrt_power pC (by norm_num),show ((1:ℝ)/64)^2 = 1/4096 by norm_num]
      exact Real.sqrt_le_sqrt (hC n ((le_max_left _ _).trans hn) i j hi hj hij)
    rw [e1]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by positivity))
      (by positivity)).trans_eq ?_
    have h5 : ((4:ℝ)^n)^2 * ((1/32)^n * (1/64)^n) = (1/128)^n := by
      rw [← pow_mul,mul_comm n,pow_mul,← mul_pow,← mul_pow]; norm_num
    rw [h16]
    linear_combination L * h5
  have x2 : S g g (tile ρ n i) (tile ρ n j) ≤ E * (1/64)^n := by
    refine (le_abs_self _).trans ((pair_cauchy hS.toPositive hg (wt i) (wt j) pg).trans ?_)
    have e1 (l : Fin 3 → ℤ) (hl : ‖dyadic n l‖ ≤ 8) :
        √(S g g (tile ρ n l) (tile ρ n l)) ≤ √(E * (1/64)^n) :=
      Real.sqrt_le_sqrt (hB n k l M g pM hg (by linarith) hM)
    refine (mul_le_mul (e1 i hi) (e1 j hj) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    exact Real.mul_self_sqrt (by positivity)
  refine (hS.cauchy sp.laplacian.window hg (wt i) (wt j) (pt i) (pt j)).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt x1) (Real.sqrt_le_sqrt x2) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans ?_
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h6 : ((1:ℝ)/2)^n * (L*E+1) ≤ ε^2 := by
    have := ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((le_max_right m m').trans hn)).trans_lt hm').le
    rwa [le_div_iff₀ (by positivity)] at this
  have h7 : ((1:ℝ)/128)^n * (1/64)^n = (1/2)^n * ((1/64)^n)^2 := by
    rw [← pow_mul,mul_comm n 2,pow_mul,← mul_pow,← mul_pow]; norm_num
  have h8 : ((1:ℝ)/2)^n * (L*E) ≤ ε^2 := by
    have : (0:ℝ) ≤ (1/2)^n := by positivity
    linarith
  calc L * (1/128)^n * (E * (1/64)^n) = (1/2)^n * (L*E) * ((1/64)^n)^2 := by
        linear_combination (L*E) * h7
    _ ≤ ε^2 * ((1/64)^n)^2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
