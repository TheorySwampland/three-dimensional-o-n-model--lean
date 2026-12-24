module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Harvest

/-! The retained waves of one alternating table are among the harmonics at
its scale. The remaining waves carry a small part of the mean square,
center/frequency.md, lines 50–62. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

/-- The sign of the representative of a frequency. -/
def lean {P : ℕ} (k : ZMod P) : Bool := decide (k.valMinAbs < 0)

theorem angle_level {L : ℕ} [NeZero L] (k : ZMod (2*L)) :
    angle k = sgn (lean k) * rung (level k) L := by
  have hL : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h : (k.valMinAbs : ℝ) = sgn (lean k) * level k := by
    rw [level,Nat.cast_natAbs,Int.cast_abs]
    by_cases hk : k.valMinAbs < 0
    · have h1 : (k.valMinAbs : ℝ) < 0 := by exact_mod_cast hk
      rw [lean,decide_eq_true hk,sgn,Bool.cond_true,abs_of_neg h1]
      ring
    · have h1 : (0:ℝ) ≤ k.valMinAbs := by exact_mod_cast not_lt.mp hk
      rw [lean,decide_eq_false hk,sgn,Bool.cond_false,abs_of_nonneg h1,one_mul]
  rw [angle,h,rung]
  push_cast
  field_simp

theorem level_le {L : ℕ} [NeZero L] (k : ZMod (2*L)) : level k ≤ L := by
  have h := ZMod.natAbs_valMinAbs_le k
  rw [level]
  omega

theorem level_ext {P : ℕ} [NeZero P] {k m : ZMod P} (h1 : level k = level m)
    (h2 : lean k = lean m) : k = m := by
  apply ZMod.injective_valMinAbs
  unfold level at h1
  unfold lean at h2
  rw [decide_eq_decide] at h2
  omega

theorem sum_level {L l : ℕ} [NeZero L] (hL : L ≤ 2*l) {G : ZMod (2*L) → ℝ} {H : ℕ → Bool → ℝ}
    (hG : ∀ k, 0 ≤ G k) (hH : ∀ h e, 0 ≤ H h e)
    (hb : ∀ k ≠ 0, G k ≤ H (level k) (lean k)) :
    ∑ k, ‖waveCoefficient L k‖^2 * G k ≤ ∑ h ∈ rungs l, ∑ e : Bool,
      ((h:ℝ)^2)⁻¹ * if h ≤ L then H h e else 0 := by
  classical
  let S := (Finset.univ : Finset (ZMod (2*L))).erase 0
  let T : ℕ × Bool → ℝ := fun z => ((z.1:ℝ)^2)⁻¹ * if z.1 ≤ L then H z.1 z.2 else 0
  have h0 : ∑ k, ‖waveCoefficient L k‖^2 * G k = ∑ k ∈ S, ‖waveCoefficient L k‖^2 * G k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (2*L))),waveCoefficient_zero,
      norm_zero,sq,zero_mul,zero_mul,zero_add]
  have h1 : ∑ k ∈ S, ‖waveCoefficient L k‖^2 * G k ≤ ∑ k ∈ S, T (level k,lean k) := by
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [T]
    rw [ite_eq_left (level_le k)]
    exact mul_le_mul (norm_waveCoefficient_sq k) (hb k (Finset.ne_of_mem_erase hk)) (hG k)
      (by positivity)
  have hi : Set.InjOn (fun k : ZMod (2*L) => (level k,lean k)) (S : Set (ZMod (2*L))) :=
    fun a _ b _ hab => level_ext (congrArg Prod.fst hab) (congrArg Prod.snd hab)
  have h2 : ∑ k ∈ S, T (level k,lean k) = ∑ z ∈ S.image (fun k => (level k,lean k)), T z :=
    (Finset.sum_image hi).symm
  have h3 : S.image (fun k => (level k,lean k)) ⊆ rungs l ×ˢ Finset.univ := fun z hz => by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_,(level_le k).trans hL⟩,
      Finset.mem_univ _⟩
    exact Nat.one_le_iff_ne_zero.mpr fun h => Finset.ne_of_mem_erase hk (level_eq_zero.mp h)
  rw [h0]
  refine (h1.trans_eq h2).trans ((Finset.sum_le_sum_of_subset_of_nonneg h3 fun z _ _ => ?_).trans_eq
    (Finset.sum_product _ _ _))
  refine mul_nonneg (by positivity) ?_
  split_ifs
  · exact hH _ _
  · exact le_rfl

/-- The retained layers of one wave have close harmonics and the same sign. -/
theorem near_close {L K : ℕ} [NeZero L] [NeZero K] {k : ZMod (2*L)} (hk : k ≠ 0)
    {m : ZMod (2*K)} (h : Near (angle k) m) :
    lean m = lean k ∧ 1 ≤ level m ∧ Close (level k) L K (level m) := by
  have hp := Real.pi_pos
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hh : (0:ℝ) < level k := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero fun h => hk (level_eq_zero.mp h))
  have hj : (0:ℝ) ≤ level m := Nat.cast_nonneg _
  let A := rung (level k) L
  let B := rung (level m) K
  have hA : 0 < A := by simp only [A,rung]; positivity
  have hB : 0 ≤ B := rung_nonneg _ _
  have hn : |sgn (lean m) * B - sgn (lean k) * A / 2| ≤ A / 4 := by
    have h1 : |angle k| = A := by
      rw [angle_level,abs_mul,abs_sgn,one_mul,abs_of_pos hA]
    unfold Near at h
    rw [h1,angle_level m,angle_level k] at h
    exact h
  have key : lean m = lean k ∧ A / 4 ≤ B ∧ B ≤ 3 * A / 4 := by
    have h1 := abs_le.mp hn
    cases hm : lean m <;> cases hk' : lean k <;>
      simp only [hm,hk',sgn,Bool.cond_true,Bool.cond_false] at h1 <;>
      first
      | exact ⟨rfl,by linarith only [h1.1,h1.2],by linarith only [h1.1,h1.2]⟩
      | (exfalso; linarith only [h1.1,h1.2,hA,hB])
  obtain ⟨h1,h2,h3⟩ := key
  have e1 : (K:ℝ) * level k ≤ 4 * L * level m := by
    have h4 : Real.pi * level k / L / 4 ≤ Real.pi * level m / K := h2
    rw [div_div,div_le_div_iff₀ (by positivity) hK] at h4
    have h5 : Real.pi * (K * level k) ≤ Real.pi * (4 * L * level m) := by linarith only [h4]
    exact le_of_mul_le_mul_left h5 hp
  have e2 : (4:ℝ) * L * level m ≤ 3 * K * level k := by
    have h4 : Real.pi * level m / K ≤ 3 * (Real.pi * level k / L) / 4 := h3
    have h5 : 3 * (Real.pi * level k / L) / 4 = 3 * Real.pi * level k / (4 * L) := by
      field_simp
    rw [h5,div_le_div_iff₀ hK (by positivity)] at h4
    have h6 : Real.pi * (4 * L * level m) ≤ Real.pi * (3 * K * level k) := by linarith only [h4]
    exact le_of_mul_le_mul_left h6 hp
  refine ⟨h1,?_,by exact_mod_cast e1,by exact_mod_cast e2⟩
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  have h4 : B = 0 := by simp only [B,rung,h0,Nat.cast_zero,mul_zero,zero_div]
  linarith only [h2,h4,hA]

open Classical in
theorem sum_near {L K k₀ : ℕ} [NeZero L] [NeZero K] (hK : K ≤ 2*k₀) {k : ZMod (2*L)} (hk : k ≠ 0)
    {F : ℝ → ℝ} (hF : ∀ x, 0 ≤ F x) :
    ∑ m ∈ Finset.univ.filter (fun m : ZMod (2*K) => Near (angle k) m),
      F (angle m) ≤ ∑ J ∈ (Finset.Icc 1 (2*k₀)).filter (Close (level k) L K),
        F (sgn (lean k) * rung J K) := by
  let S := Finset.univ.filter fun m : ZMod (2*K) => Near (angle k) m
  have hS {m : ZMod (2*K)} (hm : m ∈ S) := near_close hk (Finset.mem_filter.mp hm).2
  have hi : Set.InjOn (fun m : ZMod (2*K) => level m) (S : Set (ZMod (2*K))) :=
    fun a ha b hb hab => level_ext hab ((hS ha).1.trans (hS hb).1.symm)
  have h1 : ∑ m ∈ S, F (angle m) = ∑ J ∈ S.image fun m => level m, F (sgn (lean k) * rung J K) := by
    rw [Finset.sum_image hi]
    exact Finset.sum_congr rfl fun m hm => by rw [angle_level m,(hS hm).1]
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) fun _ _ _ => hF _
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hJ
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hS hm).2.1,(level_le m).trans hK⟩,(hS hm).2.2⟩

variable {l k₀ w L L' K : ℕ} [NeZero L] [NeZero L'] [NeZero K]

open Classical in
/-- The waves of the table which are retained. -/
def retained (L L' K : ℕ) [NeZero L] [NeZero L'] [NeZero K] : Finset (Index L L' K) :=
  Finset.univ.filter fun a => a.2.1 ≠ 0 ∧ Near (angle a.2.1) a.2.2

theorem sum_retained_le (hL : L ≤ 2*l) (hL' : L' ≤ 2*l) (hK : K ≤ 2*k₀) (a b c : ℤ)
    (U : ℤ → ℤ → ℤ → ℂ) :
    ∑ z ∈ retained L L' K, ‖weight z‖^2 *
      ‖reading w a b c U (angle z.1) (angle z.2.1) (angle z.2.2 - angle z.2.1 / 2)‖^2 ≤
        harvest l k₀ w a b c U L L' K := by
  classical
  let R (α' α ν : ℝ) : ℝ := ‖reading w a b c U α' α ν‖^2
  let O (α ν : ℝ) : ℝ := ∑ h' ∈ rungs l, ∑ e' : Bool, ((h':ℝ)^2)⁻¹ * if h' ≤ L' then
    R (sgn e' * rung h' L') α ν else 0
  have hO (α ν : ℝ) : 0 ≤ O α ν := by
    refine Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) ?_
    split_ifs
    · positivity
    · exact le_rfl
  have h1 (α ν : ℝ) : ∑ x : ZMod (2*L'), ‖waveCoefficient L' x‖^2 * R (angle x) α ν ≤ O α ν :=
    sum_level hL' (H := fun h e => R (sgn e * rung h L') α ν) (fun _ => sq_nonneg _)
      (fun _ _ => sq_nonneg _) fun x _ => by rw [angle_level x]
  have h2 : ∑ z ∈ retained L L' K, ‖weight z‖^2 *
      R (angle z.1) (angle z.2.1) (angle z.2.2 - angle z.2.1 / 2) ≤
        ∑ y : ZMod (2*L), ‖waveCoefficient L y‖^2 * ∑ m ∈ Finset.univ.filter
          (fun m : ZMod (2*K) => y ≠ 0 ∧ Near (angle y) m),
            O (angle y) (angle m - angle y / 2) := by
    have e1 : ∑ z ∈ retained L L' K, ‖weight z‖^2 *
        R (angle z.1) (angle z.2.1) (angle z.2.2 - angle z.2.1 / 2) =
        ∑ y : ZMod (2*L), ∑ m ∈ Finset.univ.filter
          (fun m : ZMod (2*K) => y ≠ 0 ∧ Near (angle y) m), ∑ x : ZMod (2*L'),
            ‖weight (x,y,m)‖^2 * R (angle x) (angle y) (angle m - angle y / 2) := by
      rw [retained,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs
      · rfl
      · exact Finset.sum_const_zero
    rw [e1]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1 (angle y) (angle m - angle y / 2))
      (sq_nonneg ‖waveCoefficient L y‖))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h3 := norm_layerCoefficient_le (K := K) (angle y) m
    have h4 : ‖weight (x,y,m)‖^2 ≤ ‖waveCoefficient L y‖^2 * ‖waveCoefficient L' x‖^2 := by
      rw [weight,norm_mul,norm_mul,mul_pow,mul_pow]
      have h5 := pow_le_one₀ (norm_nonneg (layerCoefficient K (angle y) m)) h3 (n := 2)
      calc _ = (‖waveCoefficient L y‖^2 * ‖waveCoefficient L' x‖^2) *
            ‖layerCoefficient K (angle y) m‖^2 := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) h5
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  refine h2.trans ?_
  refine sum_level hL (H := fun h e => ∑ J ∈ (Finset.Icc 1 (2*k₀)).filter (Close h L K),
    O (sgn e * rung h L) (sgn e * rung J K - sgn e * rung h L / 2))
    (fun y => Finset.sum_nonneg fun _ _ => hO _ _)
    (fun h e => Finset.sum_nonneg fun _ _ => hO _ _) fun y hy => ?_
  have h3 := sum_near (k₀ := k₀) hK hy (F := fun x => O (angle y) (x - angle y / 2))
    fun _ => hO _ _
  simp only [hy,ne_eq,not_false_eq_true,true_and]
  refine h3.trans_eq ?_
  rw [← angle_level y]

/-- The mean square of the waves which are not retained. -/
theorem sum_lost_le (hLK : 4 * L ≤ K) :
    ∑ z ∈ (retained L L' K)ᶜ, ‖weight z‖^2 ≤ 4 * L / K := by
  classical
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hc : (0:ℝ) ≤ 4 * L / K := by positivity
  have h1 (y : ZMod (2*L)) : ‖waveCoefficient L y‖^2 * ∑ m ∈ Finset.univ.filter
      (fun m : ZMod (2*K) => ¬(y ≠ 0 ∧ Near (angle y) m)), ‖layerCoefficient K (angle y) m‖^2 ≤
        ‖waveCoefficient L y‖^2 * (4 * L / K) := by
    by_cases hy : y = 0
    · subst hy
      rw [waveCoefficient_zero,norm_zero,sq,zero_mul,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hp := Real.pi_pos
    have hl : (1:ℝ) ≤ level y := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => hy (level_eq_zero.mp h)
    have ha : |angle y| = Real.pi * level y / L := abs_angle y
    have h0 : 0 < |angle y| := by rw [ha]; positivity
    have hG : 4 * Real.pi / |angle y| ≤ ((4*L : ℕ) : ℝ) := by
      rw [div_le_iff₀ h0,ha]
      push_cast
      have h2 : 4 * (L:ℝ) * (Real.pi * level y / L) = 4 * Real.pi * level y := by field_simp
      rw [h2]
      nlinarith
    have hf := far_mass (K := K) h0 (abs_angle_le y) hG hLK (Finset.univ.filter
      fun m : ZMod (2*K) => ¬(y ≠ 0 ∧ Near (angle y) m))
      (fun m hm hn => (Finset.mem_filter.mp hm).2 ⟨hy,hn⟩)
    push_cast at hf
    exact hf
  have h2 : ∑ z ∈ (retained L L' K)ᶜ, ‖weight z‖^2 =
      (∑ x : ZMod (2*L'), ‖waveCoefficient L' x‖^2) * ∑ y : ZMod (2*L),
        ‖waveCoefficient L y‖^2 * ∑ m ∈ Finset.univ.filter
          (fun m : ZMod (2*K) => ¬(y ≠ 0 ∧ Near (angle y) m)),
            ‖layerCoefficient K (angle y) m‖^2 := by
    rw [retained,Finset.compl_filter,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_filter,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [mul_zero,mul_zero]
    · simp only [weight,norm_mul,mul_pow]
  rw [h2,sum_waveCoefficient,one_mul]
  refine (Finset.sum_le_sum fun y _ => h1 y).trans_eq ?_
  rw [← Finset.sum_mul,sum_waveCoefficient,one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
