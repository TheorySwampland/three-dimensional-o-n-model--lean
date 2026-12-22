module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Definition

/-! Truncation for the amplitude comparison in the charge criterion.
The truncation level is k². A pointwise estimate replaces the contribution
outside the truncation interval by moments of orders two and four. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Truncation

def clip (L x : ℝ) : ℝ := max (-L) (min L x)

theorem continuous_clip (L : ℝ) : Continuous (clip L) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem abs_clip {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : |clip L x| ≤ L :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq {L x : ℝ} (hx : |x| ≤ L) : clip L x = x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  exact (congrArg (max (-L)) (min_eq_right h₂)).trans (max_eq_right h₁)

theorem abs_clip_le {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : |clip L x| ≤ |x| := by
  rcases le_total |x| L with h|h
  · exact (congrArg abs (clip_eq h)).le
  · exact (abs_clip hL x).trans h

theorem abs_sub_clip_le (L x y : ℝ) : |clip L x - clip L y| ≤ |x - y| := by
  rw [clip,clip,max_comm (-L),max_comm (-L),min_comm L x,min_comm L y]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max x L y L).trans ?_)
  simp

/-- Both signs of the truncated product can be tested by association. -/
def tilt (L c x y : ℝ) : ℝ := L * (x + y) + c * (clip L x * clip L y)

theorem continuous_tilt (L c : ℝ) : Continuous (Function.uncurry (tilt L c)) :=
  (continuous_const.mul (continuous_fst.add continuous_snd)).add
    (continuous_const.mul (((continuous_clip L).comp continuous_fst).mul
      ((continuous_clip L).comp continuous_snd)))

theorem tilt_left {L c : ℝ} (hL : 0 ≤ L) (hc : |c| ≤ 1) (y : ℝ) :
    Monotone (fun x => tilt L c x y) := by
  intro x z hx
  have h : c * ((clip L x - clip L z) * clip L y) ≤ (z - x) * L := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    have hh := abs_sub_clip_le L x z
    rw [abs_sub_comm x z,abs_of_nonneg (sub_nonneg.mpr hx)] at hh
    exact (mul_le_of_le_one_left (by positivity) hc).trans
      (mul_le_mul hh (abs_clip hL y) (abs_nonneg _) (sub_nonneg.mpr hx))
  dsimp only [tilt]
  linarith only [h]

theorem tilt_right {L c : ℝ} (hL : 0 ≤ L) (hc : |c| ≤ 1) (x : ℝ) :
    Monotone (tilt L c x) := by
  intro y z hy
  have hs (a b : ℝ) : tilt L c a b = tilt L c b a := by
    rw [tilt,tilt,add_comm a b,mul_comm (clip L a)]
  rw [hs x y,hs x z]
  exact tilt_left hL hc x hy

theorem product_error {k : ℝ} (hk : 0 < k) (a x y : ℝ) :
    k * |a * (x * y - clip (k^2) x * clip (k^2) y)| ≤
      a^4 + (x*y)^2 + x^2 + y^2 := by
  have h₀ : 0 ≤ k^2 := sq_nonneg _
  by_cases h : |x| ≤ k^2 ∧ |y| ≤ k^2
  · rw [clip_eq h.1,clip_eq h.2,sub_self,mul_zero,abs_zero,mul_zero]
    positivity
  have htail : k^4 ≤ x^2 + y^2 := by
    push Not at h
    rcases le_or_gt |x| (k^2) with hx|hx
    · have hy := pow_le_pow_left₀ h₀ (h hx).le 2
      rw [sq_abs] at hy
      linarith only [hy,sq_nonneg x]
    · have hy := pow_le_pow_left₀ h₀ hx.le 2
      rw [sq_abs] at hy
      linarith only [hy,sq_nonneg y]
  have hprod : |clip (k^2) x * clip (k^2) y| ≤ |x * y| := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (abs_clip_le h₀ _) (abs_clip_le h₀ _) (abs_nonneg _) (abs_nonneg _)
  have herr := (abs_sub (x*y) _).trans (add_le_add le_rfl hprod)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr (abs_nonneg _)) hk.le).trans ?_
  have hcs := sq_nonneg (k * |a| - |x*y|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at hcs
  linarith only [hcs,sq_nonneg (a^2-k^2),htail,sq_nonneg (a^2),sq_nonneg x,sq_nonneg y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Truncation
end
