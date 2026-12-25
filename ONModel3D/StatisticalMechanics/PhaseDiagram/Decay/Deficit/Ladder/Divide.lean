module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Split
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Estimate

/-! The corrected table after one report whose signal is the sum of a small part and a
rest, with explicit sizes. The step of the rest is kept exactly, the small part gives a noise and a
drift, and the remainder has the size of the small part as a factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition Table.Partition.Series

variable {J : Type} [Fintype J] [DecidableEq J] (p : Finset J → Prop) [DecidablePred p]

/-- The strength of a report `y` with the mean `ρ`. -/
def kick (y ρ : ℝ) : ℝ := (y-ρ)/(1-ρ^2)

theorem kick_le {y ρ : ℝ} (hy : y^2 = 1) (hρ : |ρ| ≤ 1/2) : |kick y ρ| ≤ 2 := by
  have h1 := abs_le.mp hρ
  have h2 : 0 < 1 - ρ^2 := by nlinarith
  rw [kick, abs_div, abs_of_pos h2, div_le_iff₀ h2]
  rcases mul_self_eq_one_iff.mp ((sq y).symm.trans hy) with h | h <;> rw [h, abs_le] <;>
    constructor <;> nlinarith

theorem kick_sq_le {y ρ : ℝ} (hy : y^2 = 1) (hρ : |ρ| ≤ 1/2) : |kick y ρ^2 - 1| ≤ 7*|ρ| := by
  have h1 := abs_le.mp hρ
  have h2 : 3/4 ≤ 1 - ρ^2 := by nlinarith
  have hy1 : |y| = 1 := by rw [← Real.sqrt_sq_eq_abs, hy, Real.sqrt_one]
  have h3 : kick y ρ^2 - 1 = ρ * (3*ρ - ρ^3 - 2*y) / (1-ρ^2)^2 := by
    rw [kick, div_pow, div_sub_one (by positivity)]
    congr 1
    linear_combination hy
  have h4 : |3*ρ - ρ^3 - 2*y| ≤ 7/2 + 1/8 := by
    have h5 := abs_sub (3*ρ - ρ^3) (2*y)
    have h6 := abs_sub (3*ρ) (ρ^3)
    have h7 := pow_le_pow_left₀ (abs_nonneg ρ) hρ 3
    rw [abs_mul, abs_two, hy1] at h5
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)] at h6
    linarith
  have h5 : 9/16 ≤ (1-ρ^2)^2 := by nlinarith
  rw [h3, abs_div, abs_mul, abs_of_pos (by linarith : 0 < (1-ρ^2)^2), div_le_iff₀ (by linarith)]
  have h6 := mul_le_mul_of_nonneg_left h4 (abs_nonneg ρ)
  have h7 := mul_le_mul_of_nonneg_left h5 (abs_nonneg ρ)
  linarith [abs_nonneg ρ]

/-- The additive part of a signal with the mean `m`. -/
def additive (m : ℝ) (M N Nr : Series J ℝ) : Series J ℝ :=
  corrected p M Nr - const m * corrected p M N

omit [Fintype J] in
theorem slope_add (m m' : ℝ) (M A B : Series J ℝ) :
    slope (m+m') M (A+B) = slope m M A + slope m' M B := by
  simp only [slope, map_add]; ring

omit [Fintype J] in
theorem additive_add (m m' : ℝ) (M N A B : Series J ℝ) :
    additive p (m+m') M N (A+B) = additive p m M N A + additive p m' M N B := by
  simp only [additive, corrected, map_add]; ring

/-- The step with the rest `v` of the signal alone. -/
def restStep (θ : ℝ) (m : ℝ) (M Mv N Nv : Series J ℝ) : Series J ℝ :=
  factor p θ (slope m M Mv) * (corrected p M N + const θ * additive p m M N Nv)

/-- The step of a corrected table for the signal `u + v`. The sizes are `g` for `u`, `a` for `v` and
`n` for the table. -/
theorem divided_step (hp : Hereditary p) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) : ∃ C, 0 < C ∧
    ∀ {y m m' g a n : ℝ} {M Mu Mv N Nu Nv : Series J ℝ}, y^2 = 1 → M ∅ = 1 → Mu ∅ = m → Mv ∅ = m' →
      |m| ≤ g → |m'| ≤ a → |m+m'| ≤ 1/2 → g ≤ 1 → a ≤ 2 → ell M ≤ C₁ → ell Mu ≤ C₁ * g →
        ell Mv ≤ C₁ * a → ell N ≤ C₁ * n → ell Nu ≤ C₁ * (g * (1+n)) → ell Nv ≤ C₁ * (a * (1+n)) →
          0 ≤ n →
          let θ := kick y (m+m')
          let b := slope (m+m') M (Mu+Mv)
          let h := additive p (m+m') M N (Nu+Nv)
          let b' := slope m' M Mv
          let h' := additive p m' M N Nv
          let Γ := corrected p M N
          ell (corrected p (after y (m+m') M (Mu+Mv)) (after y (m+m') N (Nu+Nv)) -
            restStep p θ m' M Mv N Nv - (const θ * (additive p m M N Nu -
              cut p (slope m M Mu) * Γ) - (driftOf p b Γ h - driftOf p b' Γ h'))) ≤
                C * (g * (g+a)^2 * (1+n)) := by
  obtain ⟨C₂,hC₂,h2⟩ := exists_removal_bound (J := J) C₁ hC₁
  let c : ℝ := 2 * (C₂ * C₁)
  have hCC : 1 ≤ C₂ * C₁ := one_le_mul_of_one_le_of_one_le hC₂ hC₁
  have hc : 1 ≤ c := by simp only [c]; linarith
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨C₃,hC₃,h3⟩ := split_step p (M := 3*c) (by linarith) hp
  refine ⟨C₃ * (8 * c^4), by positivity, fun {y m m' g a n M Mu Mv N Nu Nv} hy hM hu hv hg ha hρ
    hg1 ha1 hM1 hMu hMv hN hNu hNv hn => ?_⟩
  intro θ b h b' h' Γ
  obtain ⟨h4,h5⟩ := h2 M hM1
  have h5 := h5 p
  have hg0 : 0 ≤ g := (abs_nonneg m).trans hg
  have ha0 : 0 ≤ a := (abs_nonneg m').trans ha
  have hC10 : 0 ≤ C₁ := by linarith
  have hC20 : 0 ≤ C₂ := by linarith
  have hsl {x t : ℝ} {A : Series J ℝ} (hx : |x| ≤ t) (hA : ell A ≤ C₁ * t) :
      ell (slope x M A) ≤ c * t := by
    have ht : 0 ≤ t := (abs_nonneg x).trans hx
    calc ell (slope x M A) ≤ C₂ * (C₁ * t + t * C₁) := by
          refine (ell_mul_le _ _).trans (mul_le_mul h4 ?_ (ell_nonneg _) hC20)
          rw [sub_eq_add_neg]
          refine (ell_add_le _ _).trans (add_le_add hA ?_)
          rw [ell_neg, ell_const_mul]
          exact mul_le_mul hx hM1 (ell_nonneg M) ht
      _ = c * t := by simp only [c]; ring
  have had {x t : ℝ} {A : Series J ℝ} (hx : |x| ≤ t) (hA : ell A ≤ C₁ * (t * (1+n))) :
      ell (additive p x M N A) ≤ c * t * (1+n) := by
    have ht : 0 ≤ t := (abs_nonneg x).trans hx
    have k1 : ell (corrected p M A) ≤ C₂ * (C₁ * (t * (1+n))) :=
      (ell_mul_le _ _).trans (mul_le_mul h5 hA (ell_nonneg _) hC20)
    have k2 : ell (corrected p M N) ≤ C₂ * (C₁ * n) :=
      (ell_mul_le _ _).trans (mul_le_mul h5 hN (ell_nonneg _) hC20)
    have k3 := mul_le_mul hx k2 (ell_nonneg _) ht
    rw [additive, sub_eq_add_neg]
    refine (ell_add_le _ _).trans ?_
    rw [ell_neg, ell_const_mul]
    have k4 : 0 ≤ C₂ * C₁ * t := by positivity
    simp only [c]
    linarith
  have hΓ : ell Γ ≤ c * (1+n) := by
    refine (ell_mul_le _ _).trans ((mul_le_mul h5 hN (ell_nonneg _) hC20).trans ?_)
    have k4 : 0 ≤ C₂ * C₁ * n := by positivity
    simp only [c]
    linarith
  have hadd {A B : Series J ℝ} {s t : ℝ} (hA : ell A ≤ s) (hB : ell B ≤ t) :
      ell (A + B) ≤ s + t := (ell_add_le A B).trans (add_le_add hA hB)
  have eb : b = slope m M Mu + b' := slope_add _ _ _ _ _
  have eh : h = additive p m M N Nu + h' := additive_add p _ _ _ _ _ _
  have hb' : ell b' ≤ c * (g+a) := (hsl ha hMv).trans (by nlinarith [mul_nonneg hc0 hg0])
  have hb : ell b ≤ c * (g+a) := by
    rw [eb]; exact (hadd (hsl hg hMu) (hsl ha hMv)).trans_eq (by ring)
  have hs1 : c * (g+a) * (1+n) ≤ c * (g+a) * (c * (1+n)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hc) (by positivity)
  have hh' : ell h' ≤ c * (g+a) * (c * (1+n)) := (had ha hNv).trans (le_trans (by
    have : 0 ≤ c * g * (1+n) := by positivity
    linarith) hs1)
  have hh : ell h ≤ c * (g+a) * (c * (1+n)) := by
    rw [eh]; exact (hadd (had hg hNu) (had ha hNv)).trans (le_trans (le_of_eq (by ring)) hs1)
  have hdb : ell (b - b') ≤ c * g := by rw [eb, add_sub_cancel_right]; exact hsl hg hMu
  have hdh : ell (h - h') ≤ c * g * (c * (1+n)) := by
    rw [eh, add_sub_cancel_right]
    exact (had hg hNu).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hc)
      (by positivity))
  have hκ : |θ^2-1| ≤ 7 * (g+a) := (kick_sq_le hy hρ).trans
    (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hg ha)) (by norm_num))
  have hr : (Mu + Mv) ∅ = m + m' := by rw [Series.add_apply, hu, hv]
  have hρ1 : |m+m'| < 1 := by linarith
  have h6 := h3 (b := b) (b' := b') (Γ := Γ) (h := h) (h' := h') (slope_empty hM hr)
    (slope_empty hM hv) hb hb' hdb (kick_le hy hρ) hκ (by nlinarith) hΓ hh hh' hdh
  have h7 : noiseOf p b Γ h - noiseOf p b' Γ h' =
      additive p m M N Nu - cut p (slope m M Mu) * Γ := by
    simp only [noiseOf]
    rw [eb, eh, cut_add]
    ring
  rw [h7] at h6
  rw [corrected_after p hy hρ1 hM hr]
  refine h6.trans ?_
  have h8 : c * (g+a) + 7*(g+a) ≤ 8 * (c * (g+a)) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ c-1) (add_nonneg hg0 ha0)]
  calc C₃ * (c * g * (c * (g+a) + 7*(g+a)) * (c * (g+a)) * (c * (1+n))) ≤
        C₃ * (c * g * (8 * (c * (g+a))) * (c * (g+a)) * (c * (1+n))) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
