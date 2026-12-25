module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Linear

/-! The reading of a halving from three limits, summable/loss.md (3) and the
inverse triangle inequality that follows it. The form `2 V V - E` is the defect
plus the square of the two-point function, and is positive with the defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far

open Filter MeasureTheory
open Duration (Window windowed two)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The square of the seminorm `q p`. -/
def level (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (p f : Window) : ℝ :=
  defect i j ν p f f + two i j ν p f ^ 2

theorem level_eq (p f : Window) :
    level i j ν p f = 2 * two i j ν p f ^ 2 - windowed i j ν {p, p} {f, f} / 2 := by
  rw [level, defect]
  ring

theorem two_sub (p f g : Window) : two i j ν p (f - g) = two i j ν p f - two i j ν p g :=
  map_sub (twoMap i j ν p) f g

theorem defect_combine (p f g : Window) (c : ℝ) :
    defect i j ν p (c • f - g) (c • f - g) =
      c ^ 2 * defect i j ν p f f - 2 * c * defect i j ν p f g + defect i j ν p g g := by
  have h : defectForm i j ν p (c • f - g) (c • f - g) = c ^ 2 * defectForm i j ν p f f -
      2 * c * defectForm i j ν p f g + defectForm i j ν p g g := by
    have hs : defectForm i j ν p g f = defectForm i j ν p f g := defect_comm i j ν p g f
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hs]
    ring
  exact h

/-- The inverse triangle inequality for the seminorm, without square roots. -/
theorem level_split (hp : Positive i j ν) {p : Window} (hp0 : 0 ≤ p) (f g : Window) (t : ℝ) :
    t * level i j ν p g ≤ t * (1 + t) * level i j ν p f + (1 + t) * level i j ν p (g - f) := by
  have h1 := hp p ((t : ℝ) • f - (g - f)) hp0
  rw [defect_combine] at h1
  have h2 := defect_combine (i := i) (j := j) (ν := ν) p g f 1
  have h3 : defect i j ν p f (g - f) = defect i j ν p g f - defect i j ν p f f := by
    have := map_sub (defectForm i j ν p f) g f
    simp only [defectForm_apply] at this
    rw [this, defect_comm i j ν p f g]
  rw [one_smul] at h2
  rw [h3] at h1
  simp only [level, two_sub]
  rw [h2] at h1 ⊢
  nlinarith [sq_nonneg ((1 + t) * two i j ν p f - two i j ν p g)]

/-- A halving is read by the defect when the second charge of the late window
misses a fixed part of its largest value. -/
theorem drop_of_limits (hp : Positive i j ν) (p : ℕ → Window) {v θ : ℝ} (hv : 0 < v) (hθ : θ < 1)
    (hs : ∀ a, IsSource (p a) (2 ^ a / 1000))
    (near : ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℕ in atTop, ∀ b, a ≤ b → |two i j ν (p a) (wave b) - v| ≤ ε)
    (wick : ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℕ in atTop,
      |windowed i j ν {p a, p a} {wave a, wave a} / 2 - v ^ 2| ≤ ε)
    (loss : ∀ᶠ a : ℕ in atTop, ∀ b, a < b → relative i j ν b ≤ relative i j ν a / 2 →
      windowed i j ν {p a, p a} {wave b, wave b} / 2 ≤ θ * two i j ν (p a) (wave b) ^ 2) :
    Drop i j ν := by
  wlog h0 : 0 ≤ θ generalizing θ
  · exact this (θ := 0) one_pos (loss.mono fun a ha b hab hu => (ha b hab hu).trans
      (mul_le_mul_of_nonneg_right (not_le.mp h0).le (sq_nonneg _))) le_rfl
  set η := 1 - θ
  have hη : 0 < η := sub_pos.mpr hθ
  have hη1 : η ≤ 1 := by simp only [η]; linarith
  -- a common error for the squares
  have near2 : ∀ᶠ a : ℕ in atTop, ∀ b, a ≤ b →
      |two i j ν (p a) (wave b) ^ 2 - v ^ 2| ≤ η / 64 * v ^ 2 := by
    refine (near (η / 192 * v) (by positivity)).mono fun a ha b hab => ?_
    have h := abs_le.mp (ha b hab)
    rw [abs_le]
    have h1 : η / 192 * v ≤ v := by nlinarith
    constructor <;> nlinarith
  have hv2 : 0 < v ^ 2 := by positivity
  refine ⟨v ^ 2 * η ^ 2 / 16, by positivity, ?_⟩
  filter_upwards [near2, wick (η / 64 * v ^ 2) (by positivity), loss] with a h1 h2 h3 b hab hu
  refine ⟨p a, hs a, ?_⟩
  have h4 := abs_le.mp (h1 a le_rfl)
  have h5 := abs_le.mp (h1 b hab.le)
  have h6 := abs_le.mp h2
  have h7 := h3 b hab hu
  have h8 := level_split hp (hs a).nonneg (wave a) (wave b) (η / 4)
  have hX : level i j ν (p a) (wave a) ≤ (1 + 3 * η / 64) * v ^ 2 := by
    rw [level_eq]; linarith
  have hY : (1 + η) * v ^ 2 - 2 * (η / 64 * v ^ 2) ≤ level i j ν (p a) (wave b) := by
    rw [level_eq]
    have : (1 + η) * two i j ν (p a) (wave b) ^ 2 =
        2 * two i j ν (p a) (wave b) ^ 2 - θ * two i j ν (p a) (wave b) ^ 2 := by
      simp only [η]; ring
    nlinarith
  change _ ≤ level i j ν (p a) (wave b - wave a)
  set X := level i j ν (p a) (wave a)
  set Y := level i j ν (p a) (wave b)
  set Z := level i j ν (p a) (wave b - wave a)
  have h9 : η / 4 * ((1 + η) * v ^ 2 - 2 * (η / 64 * v ^ 2)) ≤
      η / 4 * (1 + η / 4) * ((1 + 3 * η / 64) * v ^ 2) + (1 + η / 4) * Z :=
    (mul_le_mul_of_nonneg_left hY (by positivity)).trans (h8.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hX (by positivity)) _))
  have h10 : v ^ 2 * η ^ 2 * (5 / 64) ≤ (1 + η / 4) * Z := by
    have hη2 : 0 ≤ v ^ 2 * η ^ 2 := by positivity
    have hη3 : v ^ 2 * η ^ 3 ≤ v ^ 2 * η ^ 2 := by
      rw [pow_succ η 2, ← mul_assoc]; exact mul_le_of_le_one_right hη2 hη1
    nlinarith
  by_contra hc
  rw [not_le] at hc
  have : (1 + η / 4) * Z < (1 + η / 4) * (v ^ 2 * η ^ 2 / 16) :=
    mul_lt_mul_of_pos_left hc (by positivity)
  have hη2 : 0 < v ^ 2 * η ^ 2 := by positivity
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far
end
