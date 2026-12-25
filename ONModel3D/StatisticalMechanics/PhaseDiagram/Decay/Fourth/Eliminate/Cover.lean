module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Tile

/-! Integer translates of the seed cover the space, so the indicator of a small ball is
bounded by finitely many bumps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace Finset
open scoped ContDiff Laplacian

variable {S : Form} {ρ : Space → ℝ}

theorem coordinate_norm {x : Space} {t : ℝ} (h : ∀ i, |x i| ≤ t) : ‖x‖ ≤ 2*t := by
  have h0 : 0 ≤ t := (abs_nonneg _).trans (h 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  have h1 (i : Fin 3) : (x i)^2 ≤ t^2 := sq_le_sq' (neg_le_of_abs_le (h i)) (le_of_abs_le (h i))
  nlinarith [h1 0,h1 1,h1 2]

theorem dyadic_norm {n : ℕ} {l : Fin 3 → ℤ} {B : ℝ} (h : ∀ i, |(l i : ℝ)| ≤ B) :
    ‖dyadic n l‖ ≤ 2*B*(1/2)^n := by
  rw [mul_assoc]
  refine coordinate_norm fun i => ?_
  change |(l i : ℝ) / 2^n| ≤ _
  rw [abs_div,abs_of_pos (show (0:ℝ) < 2^n by positivity),one_div_pow,mul_one_div]
  exact div_le_div_of_nonneg_right (h i) (by positivity)

theorem dyadic_add (n : ℕ) (i l : Fin 3 → ℤ) : dyadic n (i + l) = dyadic n i + dyadic n l := by
  ext m
  change ((i m + l m : ℤ) : ℝ) / 2^n = (i m : ℝ)/2^n + (l m : ℝ)/2^n
  push_cast
  ring

/-- An integer point at distance between one and three. -/
theorem exists_corner (z : Space) : ∃ l : Fin 3 → ℤ, (∀ i, ⌊z i⌋ - 1 ≤ l i ∧ l i ≤ ⌊z i⌋) ∧
    1 ≤ ‖z - dyadic 0 l‖ ∧ ‖z - dyadic 0 l‖ ≤ 3 := by
  refine ⟨fun i => ⌊z i⌋ - if i = 0 then 1 else 0,fun i => by dsimp only; split_ifs <;> simp,?_⟩
  set l : Fin 3 → ℤ := fun i => ⌊z i⌋ - if i = 0 then 1 else 0
  have hc (i : Fin 3) : (z - dyadic 0 l) i = z i - l i := by
    change z i - (l i : ℝ) / 2^0 = _
    rw [pow_zero,div_one]
  have hn : ‖z - dyadic 0 l‖^2 = (z 0 - l 0)^2 + (z 1 - l 1)^2 + (z 2 - l 2)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,hc,hc,hc]
  have h0 : (l 0 : ℝ) = ⌊z 0⌋ - 1 := by simp [l]
  have h1 : (l 1 : ℝ) = ⌊z 1⌋ := by simp [l]
  have h2 : (l 2 : ℝ) = ⌊z 2⌋ := by simp [l]
  have a0 := Int.floor_le (z 0)
  have b0 := Int.lt_floor_add_one (z 0)
  have a1 := Int.floor_le (z 1)
  have b1 := Int.lt_floor_add_one (z 1)
  have a2 := Int.floor_le (z 2)
  have b2 := Int.lt_floor_add_one (z 2)
  rw [h0,h1,h2] at hn
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hn]
    nlinarith [sq_nonneg (z 1 - ⌊z 1⌋),sq_nonneg (z 2 - ⌊z 2⌋)]
  · refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hn]
    nlinarith

/-- The indicator of a ball of size `2 ^ (-n)` about a dyadic point. -/
def hat (n : ℕ) (i : Fin 3 → ℤ) (x : Space) : ℝ := zoom n (disk 8) (x - dyadic n i)

theorem hat_window (n : ℕ) (i : Fin 3 → ℤ) : Window (hat n i) := by
  have := (zoom_window n (disk_window 8)).affine one_ne_zero (dyadic n i)
  simp only [one_smul] at this
  exact this

theorem hat_self (hS : Homogeneous S) (hρ : Smooth ρ) (n : ℕ) (i : Fin 3 → ℤ) :
    S (hat n i) (hat n i) (tile ρ n i) (tile ρ n i) =
      (1/1024)^n * S (disk 8) (disk 8) ρ ρ := by
  have h1 : pull n i (hat n i) = disk 8 := funext fun x => by
    simp only [pull,hat,zoom,sub_zero,sub_neg_eq_add,add_sub_cancel_right]
    rw [smul_inv_smul₀ (by positivity)]
  rw [tile_pull hS hρ n i (hat_window n i),h1]

/-- The labels of the bumps which cover a small ball. -/
def patch : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Icc (-10) 10

theorem mem_patch {l : Fin 3 → ℤ} : l ∈ patch ↔ ∀ m, -10 ≤ l m ∧ l m ≤ 10 := by
  unfold patch
  rw [Fintype.mem_piFinset]
  simp only [mem_Icc]

theorem hat_le (hρ : Seed ρ) (n : ℕ) (i : Fin 3 → ℤ) (x : Space) :
    |hat n i x| ≤ (∑ l ∈ patch, tile ρ n (i + l)) x := by
  have hn (l : Fin 3 → ℤ) : 0 ≤ tile ρ n (i + l) x := tile_nonneg hρ n _ x
  rw [Finset.sum_apply]
  have h0 : 0 ≤ hat n i x := disk_nonneg _ _
  rw [abs_of_nonneg h0]
  set z : Space := (2:ℝ)^n • (x - dyadic n i) with hz
  by_cases h8 : ‖z‖ ≤ 8
  · obtain ⟨l,hl,h1,h3⟩ := exists_corner z
    have hb (m : Fin 3) : |z m| ≤ 8 := (PiLp.norm_apply_le z m).trans h8
    have hm : l ∈ patch := by
      refine mem_patch.mpr fun m => ?_
      have e1 : (-8:ℤ) ≤ ⌊z m⌋ := Int.le_floor.mpr (by push_cast; exact neg_le_of_abs_le (hb m))
      have e3 := (abs_le.mp (hb m)).2
      have e4 := Int.floor_le (z m)
      have e5 : ((⌊z m⌋ : ℤ) : ℝ) ≤ ((8 : ℤ) : ℝ) := by push_cast; linarith
      have e2 : ⌊z m⌋ ≤ (8:ℤ) := Int.cast_le.mp e5
      have := hl m
      omega
    have he : tile ρ n (i + l) x = ρ (z - dyadic 0 l) := by
      simp only [tile,zoom,sub_zero]
      congr 1
      rw [dyadic_add,hz,← sub_sub,smul_sub _ (x - dyadic n i)]
      congr 1
      ext m
      change (2:ℝ)^n * ((l m : ℝ)/2^n) = (l m : ℝ)/2^0
      field_simp
    have h2 : 1 ≤ tile ρ n (i + l) x := by rw [he]; exact hρ.low _ h1 h3
    refine le_trans ?_ (single_le_sum (fun l _ => hn l) hm)
    exact (disk_le_one _ _).trans h2
  · have : hat n i x = 0 := by
      simp only [hat,zoom,sub_zero]
      exact disk_zero (not_le.mp h8)
    rw [this]
    exact sum_nonneg fun l _ => hn l

/-- A small ball and a separated bump. -/
theorem exists_hat_far (hS : Homogeneous S) (hs : Separate S) (hρ : Seed ρ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ n, m ≤ n → ∀ i j : Fin 3 → ℤ,
      ‖dyadic n i‖ ≤ 8 → ‖dyadic n j‖ ≤ 8 → δ ≤ ‖dyadic n i - dyadic n j‖ →
        S (hat n i) (hat n i) (tile ρ n j) (tile ρ n j) ≤ C * (1/4096)^n := by
  obtain ⟨C,m,pC,hC⟩ := exists_tile_pair hS hs hρ (half_pos hδ)
  obtain ⟨m',hm'⟩ := exists_pow_lt_of_lt_one (show 0 < min (δ/40) (2/5) by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨(patch.card)^2 * C,max m m',by positivity,fun n hn i j hi hj hij => ?_⟩
  have hp : ((1:ℝ)/2)^n < min (δ/40) (2/5) := (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    ((le_max_right _ _).trans hn)).trans_lt hm'
  have p1 := hp.trans_le (min_le_left _ _)
  have p2 := hp.trans_le (min_le_right _ _)
  have wt (l : Fin 3 → ℤ) : Window (tile ρ n l) := (tile_smooth hρ.smooth n l).window
  have pt := tile_nonneg hρ n j
  have h1 (l : Fin 3 → ℤ) (hl : l ∈ patch) : √(S (tile ρ n (i+l)) (tile ρ n (i+l)) (tile ρ n j)
      (tile ρ n j)) ≤ √(C * (1/4096)^n) := by
    have h2 : ‖dyadic n l‖ ≤ 2*10*(1/2)^n := dyadic_norm fun m => by
      have := mem_patch.mp hl m
      rw [abs_le]
      constructor
      · exact_mod_cast this.1
      · exact_mod_cast this.2
    refine Real.sqrt_le_sqrt (hC n ((le_max_left _ _).trans hn) _ _ ?_ (by linarith) ?_)
    · rw [dyadic_add]
      refine (norm_add_le _ _).trans ?_
      linarith
    · have h3 : dyadic n i - dyadic n j = (dyadic n (i+l) - dyadic n j) - dyadic n l := by
        rw [dyadic_add]; abel
      rw [h3] at hij
      have := norm_sub_le (dyadic n (i+l) - dyadic n j) (dyadic n l)
      linarith
  have h2 := (sqrt_sum hS.toPositive patch (fun l _ => wt (i+l)) (wt j) (wt j) pt pt).trans
    (sum_le_sum h1)
  rw [sum_const,nsmul_eq_mul] at h2
  refine (square_mono hS.toPositive (wt j) (window_sum patch fun l _ => wt (i+l))
    (hat_le hρ n i)).trans ((Real.sqrt_le_iff.mp h2).2.trans_eq ?_)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
