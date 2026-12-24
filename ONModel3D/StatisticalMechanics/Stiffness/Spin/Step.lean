module

public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Extension

/-! Moving the angles by a small fraction of the largest one changes the
density by a factor close to one and a bounded additive error. An angle
comparable with the largest uses the coordinate comparison. A much smaller
angle is merged with the largest one through a face diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin

open Set Real

variable {f : Momentum → ℝ} {B θ M s : ℝ} {a b : Momentum} {j : Fin 3}

private theorem half_mem_octant (ha : ∀ i, a i ∈ Ioc (0:ℝ) (1/2)) : a ∈ octant := fun i =>
  ⟨(ha i).1,by linarith [(ha i).2,two_le_pi]⟩

private theorem update_mem (ha : ∀ i, a i ∈ Ioc (0:ℝ) (1/2)) (hs : s ∈ Ioc (0:ℝ) (1/2))
    (i : Fin 3) : Function.update a j s i ∈ Ioc (0:ℝ) (1/2) := by
  by_cases hi : i = j
  · rw [hi,Function.update_self]
    exact hs
  · rw [Function.update_of_ne hi]
    exact ha i

/-- Only one factor of the comparison remains when one angle moves. -/
theorem Profile.compare_update (h : Profile f B) (ha : a ∈ octant)
    (hb : Function.update a j s ∈ octant) (hθ : 0 ≤ θ) (hs : s ≤ (1 + θ) * a j) :
    f a ≤ f (Function.update a j s) * (1 + θ) ^ 2 := by
  refine (h.compare a ha _ hb).trans (mul_le_mul_of_nonneg_left ?_ (h.nonneg _))
  rw [Finset.prod_eq_single j]
  · rw [Function.update_self]
    refine pow_le_pow_left₀ (by positivity) (max_le (by linarith) ?_) 2
    exact (div_le_iff₀ (ha j).1).mpr hs
  · intro i _ hi
    rw [Function.update_of_ne hi,div_self (ha i).1.ne',max_self,one_pow]
  · exact fun hn => absurd (Finset.mem_univ j) hn

theorem Profile.step (h : Profile f B) (hB : 0 ≤ B) (ha : ∀ i, a i ∈ Ioc (0:ℝ) (1/2))
    (hs : s ∈ Ioc (0:ℝ) (1/2)) (hθ : θ ∈ Ioc (0:ℝ) 1) (hM : 0 < M) (hm : ∃ i, M ≤ a i)
    (hd : |a j - s| ≤ θ ^ 2 * M) :
    f a ≤ (1 + θ) ^ 2 * (f (Function.update a j s) + B) := by
  have hb := update_mem (j := j) ha hs
  have hr : 1 ≤ (1 + θ) ^ 2 := one_le_pow₀ (by linarith [hθ.1])
  have hf := h.nonneg (Function.update a j s)
  rcases le_or_gt s (a j) with hle | hlt
  · refine (h.antitone (half_mem_octant ha) (half_mem_octant hb) fun i => ?_).trans
      ((le_add_of_nonneg_right hB).trans (le_mul_of_one_le_left (by positivity) hr))
    by_cases hi : i = j
    · rwa [hi,Function.update_self]
    · rw [Function.update_of_ne hi]
  have hd' : s - a j ≤ θ ^ 2 * M := by
    rwa [abs_sub_comm,abs_of_pos (sub_pos.mpr hlt)] at hd
  rcases le_or_gt (θ * M) (a j) with hj | hj
  · refine (h.compare_update (half_mem_octant ha) (half_mem_octant hb) hθ.1.le ?_).trans ?_
    · nlinarith [mul_le_mul_of_nonneg_left hj hθ.1.le]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) (by positivity)
  obtain ⟨i,hi⟩ := hm
  have hji : a j < a i := hj.trans_le ((mul_le_of_le_one_left hM.le hθ.2).trans hi)
  have hij : i ≠ j := fun e => hji.ne' (congrArg a e)
  have hmerge := h.merge (Function.update a j s)
    (fun l => ⟨(hb l).1,(hb l).2.trans (by norm_num)⟩) i j hij
    (by linarith [(hb i).2,(hb j).2]) (a j) (ha j).1
    (by rwa [Function.update_of_ne hij]) (by rwa [Function.update_self])
  have he : Function.update (Function.update (Function.update a j s) i
      (Function.update a j s i + Function.update a j s j - a j)) j (a j) =
        Function.update a i (a i + s - a j) := by
    rw [Function.update_of_ne hij,Function.update_self]
    funext l
    by_cases hl : l = j
    · rw [hl,Function.update_self,Function.update_of_ne hij.symm]
    · rw [Function.update_of_ne hl]
      by_cases hl' : l = i
      · rw [hl',Function.update_self,Function.update_self]
      · rw [Function.update_of_ne hl',Function.update_of_ne hl',Function.update_of_ne hl]
  rw [he] at hmerge
  have ho : Function.update a i (a i + s - a j) ∈ octant := by
    intro l
    by_cases hl : l = i
    · rw [hl,Function.update_self]
      exact ⟨by linarith [(ha i).1],by linarith [(ha i).2,(ha j).1,hs.2,two_le_pi]⟩
    · rw [Function.update_of_ne hl]
      exact half_mem_octant ha l
  refine (h.compare_update (half_mem_octant ha) ho hθ.1.le ?_).trans ?_
  · nlinarith [mul_le_mul_of_nonneg_left hi hθ.1.le,mul_le_mul_of_nonneg_left hθ.2
      (mul_pos hθ.1 hM).le]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hmerge (by positivity)

/-- Three coordinate moves compare any two nearby triples of angles. -/
theorem Profile.near (h : Profile f B) (hB : 0 ≤ B) (ha : ∀ i, a i ∈ Ioc (0:ℝ) (1/2))
    (hb : ∀ i, b i ∈ Ioc (0:ℝ) (1/2)) (hθ : θ ∈ Ioc (0:ℝ) 1) (hM : 0 < M)
    (hm : ∃ i, M ≤ a i ∧ M ≤ b i) (hd : ∀ j, |a j - b j| ≤ θ ^ 2 * M) :
    f a ≤ (1 + θ) ^ 6 * (f b + 3 * B) := by
  obtain ⟨i,hai,hbi⟩ := hm
  let a₁ := Function.update a 0 (b 0)
  let a₂ := Function.update a₁ 1 (b 1)
  have h₁ (l) : a₁ l ∈ Ioc (0:ℝ) (1/2) := update_mem ha (hb 0) l
  have h₂ (l) : a₂ l ∈ Ioc (0:ℝ) (1/2) := update_mem h₁ (hb 1) l
  have hi₁ : M ≤ a₁ i := by
    by_cases hi : i = 0
    · subst hi; simpa [a₁] using hbi
    · simpa [a₁,Function.update_of_ne hi] using hai
  have hi₂ : M ≤ a₂ i := by
    by_cases hi : i = 1
    · subst hi; simpa [a₂] using hbi
    · simpa [a₂,Function.update_of_ne hi] using hi₁
  have h₃ : Function.update a₂ 2 (b 2) = b := by
    funext l
    fin_cases l <;> simp [a₁,a₂]
  have s₁ := h.step hB ha (hb 0) hθ hM ⟨i,hai⟩ (hd 0)
  have s₂ := h.step (j := 1) hB h₁ (hb 1) hθ hM ⟨i,hi₁⟩ (by simpa [a₁] using hd 1)
  have s₃ := h.step (j := 2) hB h₂ (hb 2) hθ hM ⟨i,hi₂⟩ (by simpa [a₁,a₂] using hd 2)
  rw [h₃] at s₃
  have hr : 1 ≤ (1 + θ) ^ 2 := one_le_pow₀ (by linarith [hθ.1])
  have hr' : 1 ≤ (1 + θ) ^ 4 := one_le_pow₀ (by linarith [hθ.1])
  have hp : (0:ℝ) ≤ (1 + θ) ^ 2 := by positivity
  have hp' : (0:ℝ) ≤ (1 + θ) ^ 4 := by positivity
  have t₂ := mul_le_mul_of_nonneg_left s₃ hp
  have t₁ := mul_le_mul_of_nonneg_left t₂ hp
  have e₂ := mul_le_mul_of_nonneg_left s₂ hp
  have c₁ := mul_nonneg (mul_nonneg hp' (sub_nonneg.mpr hr)) hB
  have c₂ := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hr')) hB
  change f a ≤ (1 + θ) ^ 2 * (f a₁ + B) at s₁
  change (1 + θ) ^ 2 * f a₁ ≤ (1 + θ) ^ 2 * ((1 + θ) ^ 2 * (f a₂ + B)) at e₂
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin
end
