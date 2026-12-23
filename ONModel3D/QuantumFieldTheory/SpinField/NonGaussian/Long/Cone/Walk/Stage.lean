module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Stay
import Mathlib.Tactic.FieldSimp

/-! One scale of the potential estimate. At radius `l` use the constant rate `B⁴/Φ(Bl)`. The walk leaves the ball of radius `Bl` or enters the marked half ball after a time comparable to `√(Φ(l)Φ(Bl))`. Its landing tail has the same numerator, uniformly in `B`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {U k : Space → ℝ≥0∞} {W : (Space → ℝ≥0) → Space → Space → ℝ≥0∞}
  {v : Space → ℝ≥0} {x e : Space} {t r l B u : ℝ}

/-- The radial scale of the potential. -/
def size (U : Space → ℝ≥0∞) (t : ℝ) : ℝ := (mass U t).toReal

/-- A rate which is at least `B⁴/Φ(‖z‖)` on a cone about `e` between the radii
`2r` and one, and never exceeds it outside the ball of radius `r`. -/
structure Shell (U : Space → ℝ≥0∞) (B r : ℝ) (e : Space) (v : Space → ℝ≥0) : Prop where
  admissible : Admissible v
  unit : ‖e‖ = 1
  upper : ∀ z, r ≤ ‖z‖ → (v z : ℝ) ≤ B^4 / size U ‖z‖
  lower : ∀ z, 2*r ≤ ‖z‖ → ‖z‖ ≤ 1 → 2*‖z‖/B ≤ ⟪e,z⟫ → B^4 / size U ‖z‖ ≤ v z

theorem Decreasing.mass_eq (h : Decreasing U) (t : ℝ) : mass U t = ENNReal.ofReal (size U t) :=
  (ENNReal.ofReal_toReal (h.finite t)).symm

/-- The rate used at radius `l`. -/
def rate (U : Space → ℝ≥0∞) (B l : ℝ) : ℝ≥0 := Real.toNNReal (B^4 / size U (B*l))

theorem rate_pos (h : Decreasing U) (hB : 0 < B) (hl : 0 < l) : 0 < rate U B l :=
  Real.toNNReal_pos.mpr (div_pos (by positivity) (h.scale.pos (mul_pos hB hl)))

theorem rate_coe (h : Decreasing U) (hB : 0 < B) (hl : 0 < l) :
    (rate U B l : ℝ) = B^4 / size U (B*l) :=
  Real.coe_toNNReal _ (div_pos (by positivity) (h.scale.pos (mul_pos hB hl))).le

theorem rate_mass (h : Decreasing U) (hB : 0 < B) (hl : 0 < l) (s : ℝ) :
    (rate U B l : ℝ≥0∞) * mass U s = ENNReal.ofReal (B^4 / size U (B*l) * size U s) := by
  have hp : 0 ≤ B^4 / size U (B*l) := (div_pos (by positivity) (h.scale.pos (mul_pos hB hl))).le
  rw [h.mass_eq,← ENNReal.ofReal_coe_nnreal,rate_coe h hB hl,← ENNReal.ofReal_mul hp]

def outer (b : ℝ) : Set Space := {y | b ≤ ‖y‖}

theorem measurable_outer (b : ℝ) : MeasurableSet (outer b) :=
  measurableSet_le measurable_const measurable_norm

theorem lower_outer (e : Space) (l b : ℝ) : Disjoint (lower e l b) (outer b) :=
  disjoint_left.mpr fun _ h h' => not_le.mpr h.1 h'

/-- The mean time at one scale. -/
theorem Step.stage_stay (h : Step U k (rate U B l)) (hU : Decreasing U) (hB : 1 ≤ B) (hl : 0 < l)
    (he : ‖e‖ = 1) (hx : ‖x‖ ≤ l) :
    stay k (lower e l (B*l)) x ≤
      ENNReal.ofReal (B^4 / size U (B*l) * (1600 * √(size U l * size U (B*l)))) := by
  have hb := zero_lt_one.trans_le hB
  have hd := h.stay_le (b := B*l) hU hl (M := B^4 / size U (B*l) * size U l)
    (Q := B^4 / size U (B*l) * size U (B*l)) ?_ (rate_mass hU hb hl l).le ?_
    (rate_mass hU hb hl (B*l)).le he hx
  · refine hd.trans_eq (congrArg ENNReal.ofReal ?_)
    have hp := hU.scale.pos (mul_pos hb hl)
    change 0 < size U (B*l) at hp
    rw [show B^4 / size U (B*l) * size U l * (B^4 / size U (B*l) * size U (B*l)) =
      (B^4 / size U (B*l))^2 * (size U l * size U (B*l)) by ring,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
    ring
  · have hp := hU.scale.pos (mul_pos hb hl)
    have hs : size U (B*l) ≤ B^2 * size U l := hU.scale.step hl hB
    change 0 < size U (B*l) at hp
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]
    have h₁ : (1:ℝ) ≤ B^2 := one_le_pow₀ hB
    have h₂ : 0 ≤ size U l := ENNReal.toReal_nonneg
    refine hs.trans ?_
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg B) h₂) (sub_nonneg.mpr h₁)]
  · refine mul_le_mul_of_nonneg_left ?_ (div_pos (by positivity) (hU.scale.pos (mul_pos hb hl))).le
    exact hU.scale.mono hl (le_mul_of_one_le_left hl.le hB)

/-- The landing tail at one scale. -/
theorem Step.stage_tail (h : Step U k (rate U B l)) (hU : Decreasing U) (hB : 8 ≤ B) (hl : 0 < l)
    (he : ‖e‖ = 1) (hx : ‖x‖ ≤ l) (hu : B*l ≤ u) :
    leave k (lower e l (B*l)) (outer (B*l)) x {y | u ≤ ‖y‖} ≤
      ENNReal.ofReal (115200 * √(size U l * size U (B*l)) / size U u) := by
  have hb : 0 < B := by linarith only [hB]
  have hd := mul_pos hb hl
  have hu' := hd.trans_le hu
  have hs : 0 < u/6 := by positivity
  have ht := h.landing hU ENNReal.coe_ne_top (measurable_lower e l (B*l)) (measurable_outer (B*l))
    (lower_outer e l (B*l)) hs x
  have hh := ht.trans (mul_le_mul_right (h.stage_stay hU (by linarith only [hB]) hl he hx) 2)
  have hsub : {y : Space | u ≤ ‖y‖} ⊆ {y | 3*(u/6) ≤ ‖y-x‖} := by
    intro y hy
    have h₁ : u ≤ ‖y‖ := hy
    have h₂ := norm_sub_norm_le y x
    have h₃ := mul_le_mul_of_nonneg_right hB hl.le
    change 3*(u/6) ≤ ‖y-x‖
    linarith only [h₁,h₂,h₃,hx,hu,hl]
  have hp : 0 < size U (B*l) := hU.scale.pos hd
  have hp' : 0 < size U u := hU.scale.pos hu'
  have hg : size U u ≤ 36 * size U (u/6) := by
    have := hU.scale.step hs (show (1:ℝ) ≤ 6 by norm_num)
    rw [mul_div_cancel₀ _ (by norm_num : (6:ℝ) ≠ 0)] at this
    exact this.trans_eq (by norm_num [size])
  have hq : 0 < size U (u/6) := hU.scale.pos hs
  rw [rate_mass hU hb hl] at hh
  have hr : 0 < B^4 / size U (B*l) * size U (u/6) := by positivity
  have hh' := (mul_le_mul_right (measure_mono hsub) _).trans hh
  have h2 (a : ℝ) : 2 * ENNReal.ofReal a = ENNReal.ofReal (2*a) := by
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  rw [h2,mul_comm,
    ← ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hr).ne') (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos hr] at hh'
  refine hh'.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_div_iff₀ hr hp']
  have hn : 0 ≤ B^4 / size U (B*l) * √(size U l * size U (B*l)) := by positivity
  have := mul_le_mul_of_nonneg_left hg hn
  linarith only [this]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
