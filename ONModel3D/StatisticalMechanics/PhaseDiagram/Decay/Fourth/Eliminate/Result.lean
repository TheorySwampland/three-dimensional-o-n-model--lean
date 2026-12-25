module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Pair

/-! The local and outer annihilation laws force a homogeneous limit to vanish. A cube is
covered by small bumps, two separated bumps decouple, and the pairs of neighbours are few. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace Finset Filter
open scoped ContDiff Laplacian Topology

variable {S : Form} {ρ : Space → ℝ}

/-- The indicator of a unit cube at distance one from the origin. -/
def block (x : Space) : ℝ :=
  if (1 ≤ x 0 ∧ x 0 ≤ 2) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 then 1 else 0

theorem block_nonneg (x : Space) : 0 ≤ block x := by unfold block; split_ifs <;> simp

theorem block_norm {x : Space} (hx : block x ≠ 0) : ((1 ≤ x 0 ∧ x 0 ≤ 2) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) ∧
    0 ≤ x 2 ∧ x 2 ≤ 1) ∧ 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 := by
  have h : (1 ≤ x 0 ∧ x 0 ≤ 2) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 := by
    by_contra hn
    exact hx (ite_eq_right hn)
  have hn : ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  obtain ⟨⟨a0,b0⟩,⟨a1,b1⟩,a2,b2⟩ := h
  refine ⟨⟨⟨a0,b0⟩,⟨a1,b1⟩,a2,b2⟩,le_of_sq_le_sq ?_ (norm_nonneg _),
    le_of_sq_le_sq ?_ (by norm_num)⟩
  · rw [hn]; nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
  · rw [hn]; nlinarith

theorem block_window : Window block :=
  .of_le (C := 1) (K := 3) (fun x => by unfold block; split_ifs <;> simp)
    fun _ hx => (block_norm hx).2.2

theorem block_le (hρ : Seed ρ) (x : Space) : |block x| ≤ ρ x := by
  rw [abs_of_nonneg (block_nonneg x)]
  by_cases hx : block x = 0
  · rw [hx]; exact hρ.nonneg x
  · obtain ⟨_,h1,h3⟩ := block_norm hx
    refine le_trans ?_ (hρ.low x h1 h3)
    unfold block; split_ifs <;> simp

/-- The labels of the bumps which cover the cube. -/
def grid (n : ℕ) : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Icc (-1) (2^(n+1))

theorem mem_grid {n : ℕ} {l : Fin 3 → ℤ} : l ∈ grid n ↔ ∀ m, -1 ≤ l m ∧ l m ≤ 2^(n+1) := by
  unfold grid
  rw [Fintype.mem_piFinset]
  simp only [mem_Icc]

theorem grid_card (n : ℕ) : ((grid n).card : ℝ) ≤ 64 * 8^n := by
  have h1 : (grid n).card = (2^(n+1) + 2)^3 := by
    unfold grid
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc,prod_const,card_univ,Fintype.card_fin]
    congr 1
  have h2 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have h3 : ((2:ℝ)^n)^3 = 8^n := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [h1]
  push_cast
  rw [← h3,show (64:ℝ) * (2^n)^3 = (4*2^n)^3 by ring]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  rw [pow_succ]
  linarith

theorem grid_norm {n : ℕ} {l : Fin 3 → ℤ} (hl : l ∈ grid n) : ‖dyadic n l‖ ≤ 8 := by
  have h2 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  refine (dyadic_norm (B := 2^(n+1)) fun m => ?_).trans ?_
  · obtain ⟨h3,h4⟩ := mem_grid.mp hl m
    have h5 : (-1:ℝ) ≤ l m := by exact_mod_cast h3
    have h6 : (l m : ℝ) ≤ 2^(n+1) := by exact_mod_cast h4
    refine abs_le.mpr ⟨?_,h6⟩
    rw [pow_succ]; linarith
  · have h7 : (2:ℝ)^n * (1/2)^n = 1 := by rw [← mul_pow]; norm_num
    rw [pow_succ]
    linarith

theorem block_cover (hρ : Seed ρ) (n : ℕ) (x : Space) :
    block x ≤ (∑ l ∈ grid n, tile ρ n l) x := by
  rw [Finset.sum_apply]
  have hn (l : Fin 3 → ℤ) : 0 ≤ tile ρ n l x := tile_nonneg hρ n l x
  by_cases hx : block x = 0
  · rw [hx]; exact sum_nonneg fun l _ => hn l
  have h2 : (0:ℝ) < 2^n := by positivity
  obtain ⟨⟨⟨a0,b0⟩,⟨a1,b1⟩,a2,b2⟩,_,_⟩ := block_norm hx
  have hb : ∀ m : Fin 3, 0 ≤ x m ∧ x m ≤ 2 := fun
    | 0 => ⟨by linarith,b0⟩
    | 1 => ⟨a1,by linarith⟩
    | 2 => ⟨a2,by linarith⟩
  obtain ⟨l,hl,h1,h3⟩ := exists_corner ((2:ℝ)^n • x)
  have hm : l ∈ grid n := by
    refine mem_grid.mpr fun m => ?_
    have hz : ((2:ℝ)^n • x) m = 2^n * x m := rfl
    have e1 : (0:ℤ) ≤ ⌊((2:ℝ)^n • x) m⌋ := by
      rw [hz]; exact Int.floor_nonneg.mpr (mul_nonneg h2.le (hb m).1)
    have e3 := Int.floor_le (((2:ℝ)^n • x) m)
    have e4 : (2:ℝ)^n * x m ≤ 2^n * 2 := mul_le_mul_of_nonneg_left (hb m).2 h2.le
    have e5 : ((⌊((2:ℝ)^n • x) m⌋ : ℤ) : ℝ) ≤ ((2^(n+1) : ℤ) : ℝ) := by
      push_cast
      rw [pow_succ]
      rw [hz] at e3 ⊢
      linarith
    have e2 : ⌊((2:ℝ)^n • x) m⌋ ≤ (2:ℤ)^(n+1) := Int.cast_le.mp e5
    have := hl m
    omega
  have he : tile ρ n l x = ρ ((2:ℝ)^n • x - dyadic 0 l) := by
    simp only [tile,zoom,sub_zero]
    rw [smul_sub]
    congr 2
    ext m
    change (2:ℝ)^n * ((l m : ℝ)/2^n) = (l m : ℝ)/2^0
    field_simp
  have h4 : 1 ≤ tile ρ n l x := by rw [he]; exact hρ.low _ h1 h3
  refine le_trans ?_ (single_le_sum (fun l _ => hn l) hm)
  refine le_trans ?_ h4
  unfold block; split_ifs <;> simp

/-- The labels close to a given one are few. -/
theorem near_card (I : Finset (Fin 3 → ℤ)) (k p : ℕ) (i : Fin 3 → ℤ) :
    ((I.filter fun j => ‖dyadic (k+p) i - dyadic (k+p) j‖ < (1/2)^p).card : ℝ) ≤ 27 * 8^k := by
  have hs : (I.filter fun j => ‖dyadic (k+p) i - dyadic (k+p) j‖ < (1/2)^p) ⊆
      Fintype.piFinset fun m => Icc (i m - 2^k) (i m + 2^k) := fun j hj => by
    have h1 := (mem_filter.mp hj).2
    rw [Fintype.mem_piFinset]
    intro m
    have h2 := (PiLp.norm_apply_le (dyadic (k+p) i - dyadic (k+p) j) m).trans h1.le
    change |(i m : ℝ)/2^(k+p) - (j m : ℝ)/2^(k+p)| ≤ _ at h2
    rw [← sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2^(k+p) by positivity),
      div_le_iff₀ (by positivity),pow_add,show ((1:ℝ)/2)^p * (2^k*2^p) = 2^k by
        rw [mul_left_comm,← mul_pow]; norm_num,abs_le] at h2
    have h3 : ((j m - 2^k : ℤ) : ℝ) ≤ ((i m : ℤ) : ℝ) := by push_cast; linarith [h2.1]
    have h4 : ((i m - 2^k : ℤ) : ℝ) ≤ ((j m : ℤ) : ℝ) := by push_cast; linarith [h2.2]
    have h3 := Int.cast_le.mp h3
    have h4 := Int.cast_le.mp h4
    rw [mem_Icc]
    constructor <;> linarith
  have hc := card_le_card hs
  have h1 : (Fintype.piFinset fun m : Fin 3 => Icc (i m - 2^k) (i m + 2^k)).card = (2*2^k+1)^3 := by
    rw [Fintype.card_piFinset]
    have (m : Fin 3) : (Icc (i m - 2^k) (i m + 2^k)).card = 2*2^k+1 := by
      rw [Int.card_Icc]
      have : i m + 2^k + 1 - (i m - 2^k) = ((2*2^k+1 : ℕ) : ℤ) := by push_cast; ring
      rw [this,Int.toNat_natCast]
    simp only [this,prod_const,card_univ,Fintype.card_fin]
  rw [h1] at hc
  have hc' : ((I.filter fun j => ‖dyadic (k+p) i - dyadic (k+p) j‖ < (1/2)^p).card : ℝ) ≤
      (2*2^k+1)^3 := by exact_mod_cast hc
  refine hc'.trans ?_
  have h2 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have h3 : ((2:ℝ)^k)^3 = 8^k := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [← h3,show (27:ℝ) * (2^k)^3 = (3*2^k)^3 by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 3

/-- The form of the seed and the cube vanishes. -/
theorem block_seed (hS : Homogeneous S) (hs : Separate S) (hρ : Seed ρ) :
    S ρ ρ block block ≤ 0 := by
  obtain ⟨C,pC,hC⟩ := exists_tile_bound hS hs hρ
  obtain ⟨M,pM,hM⟩ := hρ.smooth.exists_bound
  have wρ := hρ.smooth.window
  refine le_of_forall_pos_le_add fun η hη => ?_
  rw [zero_add]
  obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one (show 0 < η/(3456*(C*M^2+1)) by positivity)
    (show (1/8:ℝ) < 1 by norm_num)
  obtain ⟨m,hm⟩ := separated_small hS hs hρ (δ := (1/2)^p) (ε := η/8192) (by positivity)
    (by positivity)
  set n := m + p
  have wt (l : Fin 3 → ℤ) : Window (tile ρ n l) := (tile_smooth hρ.smooth n l).window
  have wT : Window (∑ l ∈ grid n, tile ρ n l) := window_sum _ fun l _ => wt l
  have h1 := hS.mono wρ block_window block_window wT wT block_nonneg block_nonneg
    (block_cover hρ n) (block_cover hρ n)
  refine h1.trans ?_
  simp only [map_sum,LinearMap.sum_apply]
  have hd : ∀ x, |ρ x| ≤ M * disk (8*2^0) x := le_disk hM fun x hx =>
    (hρ.far x hx).trans (by norm_num)
  have a1 (l : Fin 3 → ℤ) (hl : l ∈ grid n) : √(S ρ ρ (tile ρ n l) (tile ρ n l)) ≤
      √(C*M^2 * (1/64)^n) := Real.sqrt_le_sqrt ((hC n 0 l M ρ pM wρ
        ((grid_norm hl).trans (by norm_num)) hd).trans_eq (by ring))
  have a2 (i j : Fin 3 → ℤ) (hi : i ∈ grid n) (hj : j ∈ grid n) :
      S ρ ρ (tile ρ n i) (tile ρ n j) ≤ C*M^2 * (1/64)^n :=
    ((le_abs_self _).trans (pair_cauchy hS.toPositive wρ (wt i) (wt j) hρ.nonneg)).trans
      ((mul_le_mul (a1 i hi) (a1 j hj) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt (by positivity)))
  have p64 : (0:ℝ) < (1/64)^n := by positivity
  have a3 (i : Fin 3 → ℤ) (hi : i ∈ grid n) :
      ∑ j ∈ grid n, S ρ ρ (tile ρ n i) (tile ρ n j) ≤
        (27*8^m) * (C*M^2 * (1/64)^n) + (64*8^n) * (η/8192 * (1/64)^n) := by
    rw [← sum_filter_add_sum_filter_not (grid n) fun j => ‖dyadic n i - dyadic n j‖ < (1/2)^p]
    refine add_le_add ?_ ?_
    · refine (sum_le_card_nsmul _ _ (C*M^2 * (1/64)^n) fun j hj =>
        a2 i j hi (mem_filter.mp hj).1).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (near_card (grid n) m p i) (by positivity)
    · refine (sum_le_card_nsmul _ _ (η/8192 * (1/64)^n) fun j hj => ?_).trans ?_
      · exact hm n (Nat.le_add_right m p) i j (grid_norm hi) (grid_norm (mem_filter.mp hj).1)
          (not_lt.mp (mem_filter.mp hj).2)
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (grid_card n)) (by positivity)
        exact_mod_cast card_filter_le _ _
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ a3).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (grid_card n) (by positivity)).trans ?_
  have b1 : (8:ℝ)^n * 8^n * (1/64)^n = 1 := by rw [← mul_pow,← mul_pow]; norm_num
  have b2 : (8:ℝ)^m = 8^n * (1/8)^p := by
    rw [show n = m + p from rfl,pow_add,mul_assoc,← mul_pow]; norm_num
  have b3 : (64 * (8:ℝ)^n) * ((27*8^m) * (C*M^2 * (1/64)^n) + (64*8^n) * (η/8192 * (1/64)^n)) =
      1728 * (C*M^2) * (1/8)^p + η/2 := by
    rw [b2]
    linear_combination (1728 * (C*M^2) * (1/8)^p + η/2) * b1
  rw [b3]
  have b4 := (lt_div_iff₀ (by positivity)).mp hp
  have b5 : (0:ℝ) ≤ (1/8)^p := by positivity
  linarith

/-- The local and outer laws force the form to vanish on nonnegative windows. -/
theorem vanish (hS : Homogeneous S) (ho : Outer S) (hl : Local S) :
    ∀ f : Space → ℝ, Window f → (∀ x, 0 ≤ f x) → S f f f f = 0 := by
  intro f wf pf
  obtain ⟨ρ,hρ⟩ := exists_seed
  have hs := separate hS ho hl
  have h0 : S block block block block ≤ 0 :=
    (square_mono hS.toPositive block_window hρ.smooth.window (block_le hρ)).trans
      (block_seed hS hs hρ)
  obtain ⟨R,C,pR,pC,hC⟩ := wf.exists_disk
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*R) (show (1:ℝ) < 2 by norm_num)
  have h2k : (0:ℝ) < 2^k := by positivity
  let c : Fin 3 → ℤ := ![3,1,1]
  let b : Space → ℝ := fun x => block (x - -dyadic 1 c)
  have wb : Window b := by
    have := block_window.affine one_ne_zero (-dyadic 1 c)
    simp only [one_smul] at this
    exact this
  let G : Space → ℝ := fun x => b (((2:ℝ)^k)⁻¹ • x - 0)
  have wG : Window G := wb.affine (inv_ne_zero h2k.ne') 0
  have e1 : (fun x => G ((2:ℝ)^k • x - 0)) = b := funext fun x => by
    simp only [G,sub_zero]
    rw [inv_smul_smul₀ h2k.ne']
  have e2 : (fun x => b (x - dyadic 1 c)) = block := funext fun x => by
    simp only [b,sub_neg_eq_add,sub_add_cancel]
  have h1 : S G G G G ≤ 0 := by
    rw [dilate hS k wG wG wG wG,e1,← slide hS 1 c wb wb wb wb,e2]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
  have h2 : ∀ x, |f x| ≤ C * G x := fun x => by
    refine (hC R le_rfl x).trans (mul_le_mul_of_nonneg_left ?_ pC)
    by_cases hx : ‖x‖ ≤ R
    · rw [disk_one hx]
      have hm (m : Fin 3) : |(((2:ℝ)^k)⁻¹ * x m)| ≤ 1/2 := by
        have h3 : |x m| ≤ R := (PiLp.norm_apply_le x m).trans hx
        rw [abs_mul,abs_of_pos (inv_pos.mpr h2k),inv_mul_le_iff₀ h2k]
        linarith
      have h3 (m : Fin 3) := abs_le.mp (hm m)
      refine le_of_eq (ite_eq_left ?_).symm
      have e0 : (((2:ℝ)^k)⁻¹ • x - 0 - -dyadic 1 c) 0 = ((2:ℝ)^k)⁻¹ * x 0 - 0 - -((3:ℤ)/2^1) := rfl
      have e3 : (((2:ℝ)^k)⁻¹ • x - 0 - -dyadic 1 c) 1 = ((2:ℝ)^k)⁻¹ * x 1 - 0 - -((1:ℤ)/2^1) := rfl
      have e4 : (((2:ℝ)^k)⁻¹ • x - 0 - -dyadic 1 c) 2 = ((2:ℝ)^k)⁻¹ * x 2 - 0 - -((1:ℤ)/2^1) := rfl
      rw [e0,e3,e4]
      push_cast
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith [(h3 0).1,(h3 0).2,(h3 1).1,(h3 1).2,(h3 2).1,
        (h3 2).2]
    · rw [disk_zero (not_le.mp hx)]; exact block_nonneg _
  have h3 := (le_abs_self _).trans (hS.abs_le_scale wG pC pC pC pC h2 h2 h2 h2)
  refine le_antisymm (h3.trans ?_) (hS.nonneg f f f wf wf wf pf pf)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
