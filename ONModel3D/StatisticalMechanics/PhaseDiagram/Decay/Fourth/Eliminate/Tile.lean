module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Growth

/-! Bumps of size `2 ^ (-n)` at dyadic points in one pair: the bound uniform in the size,
and the decay for two separated pairs of bumps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace
open scoped ContDiff Laplacian

variable {S : Form} {ρ F : Space → ℝ}

/-- The bump of size `2 ^ (-n)` at a dyadic point. -/
def tile (ρ : Space → ℝ) (n : ℕ) (j : Fin 3 → ℤ) (x : Space) : ℝ := zoom n ρ (x - dyadic n j)

theorem tile_smooth (hρ : Smooth ρ) (n : ℕ) (j : Fin 3 → ℤ) : Smooth (tile ρ n j) :=
  Smooth.shifted (hρ.affine (by positivity) 0) _

theorem tile_nonneg (hρ : Seed ρ) (n : ℕ) (j : Fin 3 → ℤ) (x : Space) : 0 ≤ tile ρ n j x :=
  hρ.nonneg _

theorem zoom_far {T : ℝ} (hF : ∀ x, F x ≠ 0 → ‖x‖ ≤ T) (n : ℕ) (x : Space) (hx : zoom n F x ≠ 0) :
    ‖x‖ ≤ T * (1/2)^n := by
  have h := hF _ hx
  rw [sub_zero,norm_smul,Real.norm_of_nonneg (by positivity)] at h
  rw [one_div_pow,mul_one_div,le_div_iff₀' (by positivity)]
  exact h

theorem tile_far (hρ : Seed ρ) (n : ℕ) (j : Fin 3 → ℤ) (x : Space) (hx : tile ρ n j x ≠ 0) :
    ‖x - dyadic n j‖ ≤ 4 * (1/2)^n := zoom_far hρ.far n _ hx

/-- The window seen from a bump. -/
def pull (n : ℕ) (j : Fin 3 → ℤ) (F : Space → ℝ) (x : Space) : ℝ :=
  F (((2:ℝ)^n)⁻¹ • x - -dyadic n j)

theorem pull_window (n : ℕ) (j : Fin 3 → ℤ) (hF : Window F) : Window (pull n j F) :=
  hF.affine (by positivity) _

theorem tile_pull (hS : Homogeneous S) (hρ : Smooth ρ) (n : ℕ) (j : Fin 3 → ℤ) (hF : Window F) :
    S F F (tile ρ n j) (tile ρ n j) = (1/1024)^n * S (pull n j F) (pull n j F) ρ ρ := by
  have h2 : (2:ℝ)^n ≠ 0 := by positivity
  have hw := pull_window n j hF
  have wρ := hρ.window
  have h1 : (fun x => zoom n (pull n j F) (x - dyadic n j)) = F := funext fun x => by
    simp only [zoom,pull,sub_zero]
    rw [inv_smul_smul₀ h2,sub_neg_eq_add,sub_add_cancel]
  have h3 := slide hS n j (zoom_window n hw) (zoom_window n hw) (zoom_window n wρ)
    (zoom_window n wρ)
  rw [h1] at h3
  have h4 : S (pull n j F) (pull n j F) ρ ρ =
      1024^n * S (zoom n (pull n j F)) (zoom n (pull n j F)) (zoom n ρ) (zoom n ρ) :=
    dilate hS n hw hw wρ wρ
  rw [h4,← h3,← mul_assoc,← mul_pow]
  norm_num
  rfl

/-- The form with a pair of equal bumps is bounded uniformly in their size. -/
theorem exists_tile_bound (hS : Homogeneous S) (hs : Separate S) (hρ : Seed ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (j : Fin 3 → ℤ) (M : ℝ) (F : Space → ℝ), 0 ≤ M → Window F →
      ‖dyadic n j‖ ≤ 8*2^m → (∀ x, |F x| ≤ M * disk (8*2^m) x) →
        S F F (tile ρ n j) (tile ρ n j) ≤ C * M^2 * 16^m * (1/64)^n := by
  obtain ⟨C,pC,hC⟩ := exists_growth hS hs hρ
  refine ⟨16*C,by positivity,fun n m j M F pM wF hj hF => ?_⟩
  have h2n : (0:ℝ) < 2^n := by positivity
  have h1 : ∀ x, |pull n j F x| ≤ M * disk (8*2^(m+1+n)) x := fun x => by
    refine (hF _).trans (mul_le_mul_of_nonneg_left ?_ pM)
    by_cases hx : ‖((2:ℝ)^n)⁻¹ • x - -dyadic n j‖ ≤ 8*2^m
    · rw [disk_one hx,disk_one]
      have h3 := norm_sub_norm_le (((2:ℝ)^n)⁻¹ • x) (-dyadic n j)
      rw [norm_neg,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h2n).le] at h3
      have h4 : (2^n)⁻¹ * ‖x‖ ≤ 8*2^(m+1) := by rw [pow_succ]; linarith
      rw [inv_mul_le_iff₀ h2n] at h4
      rw [pow_add]; linarith
    · rw [disk_zero (not_le.mp hx)]; exact disk_nonneg _ _
  rw [tile_pull hS hρ.smooth n j wF]
  have h5 := (square_scale hS.toPositive hρ.smooth.window (disk_window _) h1).trans
    (mul_le_mul_of_nonneg_left (hC _) (sq_nonneg M))
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
  have h6 : ((1:ℝ)/1024)^n * 16^n = (1/64)^n := by rw [← mul_pow]; norm_num
  rw [pow_add,pow_succ]
  linear_combination (C * M^2 * 16^m * 16) * h6

/-- Two separated pairs of equal bumps. -/
theorem exists_tile_pair (hS : Homogeneous S) (hs : Separate S) (hρ : Seed ρ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ n, m ≤ n → ∀ i j : Fin 3 → ℤ,
      ‖dyadic n i‖ ≤ 16 → ‖dyadic n j‖ ≤ 16 → δ ≤ ‖dyadic n i - dyadic n j‖ →
        S (tile ρ n i) (tile ρ n i) (tile ρ n j) (tile ρ n j) ≤ C * (1/4096)^n := by
  obtain ⟨C,pC,hC⟩ := exists_tile_bound hS hs hρ
  obtain ⟨M,pM,hM⟩ := hρ.smooth.exists_bound
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ/16 by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨C * M^2 * 16^2 * 64^m,m,by positivity,fun n hn i j hi hj hij => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  set d := dyadic (m+k) i
  obtain ⟨q,hq,eq⟩ := seed_zoom hρ k
  have h2m : (0:ℝ) < 2^m := by positivity
  have p1 : (0:ℝ) < (1/2)^m := by positivity
  let β : Space → ℝ := fun x => zoom m ρ (x - d)
  let u : Space → ℝ := fun x => (1/4:ℝ)^m * zoom m q (x - d)
  have sz : Smooth (zoom m q) := hq.smooth.affine h2m.ne' 0
  have su : Smooth u := ⟨contDiff_const.mul (sz.shifted d).smooth,
    (sz.shifted d).compact.mul_left (f := fun _ => (1/4:ℝ)^m)⟩
  have lu : Δ u = fun x => zoom m (Δ q) (x - d) := by
    have h1 : u = (1/4:ℝ)^m • fun x => zoom m q (x - d) := rfl
    funext x
    rw [h1,laplacian_smul _ ((sz.shifted d).smooth.contDiffAt.of_le (by simp)),laplace_shift sz,
      laplace_zoom hq.smooth]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [← mul_assoc,← mul_pow]
    norm_num
  have wβ : Window β := (Smooth.shifted (hρ.smooth.affine h2m.ne' 0) d).window
  have e1 : tile ρ (m+k) i = (1/8:ℝ)^k • (β + Δ u) := funext fun x => by
    have h1 : tile ρ (m+k) i x = zoom k ρ ((2:ℝ)^m • (x - d) - 0) := by
      simp only [tile,zoom,sub_zero,smul_smul]
      rw [← pow_add,add_comm k m]
    rw [h1,eq,lu]
    rfl
  have p2 : ((1:ℝ)/2)^(m+k) ≤ (1/2)^m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h1 := drop hS hs wβ (tile_smooth hρ.smooth (m+k) j).window (tile_nonneg hρ (m+k) j) su
    (δ := 8*(1/2)^m) (by positivity) fun x y hy hx => by
      have h3 := tile_far hρ (m+k) j x hx
      have h4 := zoom_far hq.inside m _ (right_ne_zero_of_mul hy)
      have h5 : d - dyadic (m+k) j = -(x - y) + (x - dyadic (m+k) j) - (y - d) := by abel
      have h6 := (norm_sub_le (-(x - y) + (x - dyadic (m+k) j)) (y - d)).trans
        (add_le_add_left (norm_add_le _ _) _)
      rw [← h5,norm_neg] at h6
      linarith
  have h3 := hC (m+k) 2 j M β pM wβ (by linarith) (le_disk (fun x => hM _) fun x hx => by
    have h4 := zoom_far hρ.far m _ hx
    have h5 := norm_sub_norm_le x d
    have h6 : ((1:ℝ)/2)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith)
  rw [e1]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [h1,← mul_assoc,← mul_pow]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  have h7 : ((1:ℝ)/8 * (1/8))^k * (1/64)^(m+k) = 64^m * (1/4096)^(m+k) := by
    rw [pow_add,pow_add,show (1:ℝ)/4096 = 1/64 * (1/64) by norm_num,mul_pow (1/64:ℝ),
      mul_pow (1/64:ℝ),show (1:ℝ)/8 * (1/8) = 1/64 by norm_num]
    have h8 : (64:ℝ)^m * (1/64)^m = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-((1/64:ℝ)^m * (1/64)^k * (1/64)^k)) * h8
  linear_combination (C * M^2 * 16^2) * h7

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
