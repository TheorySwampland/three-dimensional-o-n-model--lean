module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Reflection of the plane in the unit circle. A disk that does not contain
the centre is exchanged with a disk, and small disks stay small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Filter Metric Set
open scoped Topology

/-- Reflection in the unit circle. The centre is sent to itself. -/
def flip (z : ℂ) : ℂ := (starRingEnd ℂ z)⁻¹

theorem flip_zero : flip 0 = 0 := by simp [flip]

theorem flip_twice (z : ℂ) : flip (flip z) = z := by simp [flip]

theorem flip_norm (z : ℂ) : ‖flip z‖ = ‖z‖⁻¹ := by simp [flip]

theorem flip_ne {z : ℂ} (hz : z ≠ 0) : flip z ≠ 0 := by simpa [flip] using hz

theorem flip_smul (s : ℝ) (z : ℂ) : flip (s • z) = s⁻¹ • flip z := by
  simp [flip, mul_comm]

theorem flip_eq (z : ℂ) : flip z = (‖z‖ ^ 2)⁻¹ • z := by
  rw [flip, Complex.inv_def, starRingEnd_self_apply, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
    Complex.real_smul, mul_comm]

theorem continuousAt_flip {z : ℂ} (hz : z ≠ 0) : ContinuousAt flip z :=
  Complex.continuous_conj.continuousAt.inv₀ (by simpa using hz)

theorem isOpen_flip {A : Set ℂ} (hA : IsOpen A) (h : 0 ∉ A) : IsOpen (flip ⁻¹' A) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hz₀ : z ≠ 0 := by
    rintro rfl
    exact h (by rwa [mem_preimage, flip_zero] at hz)
  exact (continuousAt_flip hz₀).preimage_mem_nhds (hA.mem_nhds hz)

private theorem dist_sq (z w : ℂ) : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem positive {c : ℂ} {s : ℝ} (hs : 0 ≤ s) (h : s < ‖c‖) : 0 < ‖c‖ ^ 2 - s ^ 2 := by
  rw [sub_pos]
  exact pow_lt_pow_left₀ h hs two_ne_zero

/-- The power of a point for a circle and for its reflection. -/
private theorem flip_power {c z : ℂ} {s : ℝ} (hs : 0 ≤ s) (h : s < ‖c‖) (hz : z ≠ 0) :
    ‖z‖ ^ 2 * (dist (flip z) c ^ 2 - s ^ 2) = (‖c‖ ^ 2 - s ^ 2) *
      (dist z ((‖c‖ ^ 2 - s ^ 2)⁻¹ • c) ^ 2 - (s / (‖c‖ ^ 2 - s ^ 2)) ^ 2) := by
  have hk := positive hs h
  set k := ‖c‖ ^ 2 - s ^ 2 with hk'
  have hc : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hn : 0 < ‖z‖ ^ 2 := by positivity
  have hz' : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [dist_sq, dist_sq, flip_eq, Complex.smul_re, Complex.smul_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  set n := ‖z‖ ^ 2
  have h₁ : n * ((n⁻¹ * z.re - c.re) ^ 2 + (n⁻¹ * z.im - c.im) ^ 2 - s ^ 2) =
      1 - 2 * (c.re * z.re + c.im * z.im) + k * n := by
    have : n * ((n⁻¹ * z.re - c.re) ^ 2 + (n⁻¹ * z.im - c.im) ^ 2 - s ^ 2) =
        (z.re ^ 2 + z.im ^ 2) / n - 2 * (c.re * z.re + c.im * z.im) +
          (c.re ^ 2 + c.im ^ 2 - s ^ 2) * n := by
      field_simp
      ring
    rw [this, ← hz', ← hc, ← hk', div_self hn.ne']
  have h₂ : k * ((z.re - k⁻¹ * c.re) ^ 2 + (z.im - k⁻¹ * c.im) ^ 2 - (s / k) ^ 2) =
      1 - 2 * (c.re * z.re + c.im * z.im) + k * n := by
    have : k * ((z.re - k⁻¹ * c.re) ^ 2 + (z.im - k⁻¹ * c.im) ^ 2 - (s / k) ^ 2) =
        k * (z.re ^ 2 + z.im ^ 2) - 2 * (c.re * z.re + c.im * z.im) +
          (c.re ^ 2 + c.im ^ 2 - s ^ 2) / k := by
      field_simp
      ring
    rw [this, ← hz', ← hc, ← hk', div_self hk.ne']
    ring
  rw [h₁, h₂]

/-- The image of a disk that does not contain the centre. -/
theorem flip_ball {c z : ℂ} {s : ℝ} (hs : 0 < s) (h : s < ‖c‖) :
    flip z ∈ ball c s ↔ z ∈ ball ((‖c‖ ^ 2 - s ^ 2)⁻¹ • c) (s / (‖c‖ ^ 2 - s ^ 2)) := by
  have hk := positive hs.le h
  rcases eq_or_ne z 0 with rfl | hz
  · rw [flip_zero, mem_ball, mem_ball, dist_zero_left, dist_zero_left, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hk).le, inv_mul_eq_div, div_lt_div_iff_of_pos_right hk]
  have hn : 0 < ‖z‖ ^ 2 := by positivity
  have he := flip_power hs.le h hz
  rw [mem_ball, mem_ball, ← sq_lt_sq₀ dist_nonneg hs.le, ← sq_lt_sq₀ dist_nonneg (div_pos hs hk).le]
  constructor
  · intro hl
    have h₁ := mul_neg_of_pos_of_neg hn (sub_neg.mpr hl)
    rw [he] at h₁
    exact sub_neg.mp (neg_of_mul_neg_right h₁ hk.le)
  · intro hl
    have h₁ := mul_neg_of_pos_of_neg hk (sub_neg.mpr hl)
    rw [← he] at h₁
    exact sub_neg.mp (neg_of_mul_neg_right h₁ hn.le)

/-- The reflection of a closed disk that may be a single point. -/
theorem flip_closedBall {c z : ℂ} {s : ℝ} (hs : 0 ≤ s) (h : s < ‖c‖)
    (hz : z ∈ closedBall ((‖c‖ ^ 2 - s ^ 2)⁻¹ • c) (s / (‖c‖ ^ 2 - s ^ 2))) : flip z ∈ closedBall c s := by
  have hk := positive hs h
  have hz₀ : z ≠ 0 := by
    rintro rfl
    rw [mem_closedBall, dist_zero_left, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hk).le,
      inv_mul_eq_div, div_le_div_iff_of_pos_right hk] at hz
    exact hz.not_gt h
  have hn : 0 < ‖z‖ ^ 2 := by positivity
  have he := flip_power hs h hz₀
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg (div_nonneg hs hk.le)] at hz
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg hs]
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hz)
  rw [← he] at h₁
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h₁ hn)

/-- Every neighbourhood of a reflected point contains a slightly enlarged
image of a small disk. -/
theorem exists_flip_ball {x : ℂ} (hx : x ≠ 0) {B : Set ℂ} (hB : IsOpen B) (h : flip x ∈ B) :
    ∃ s R : ℝ, 0 < s ∧ s < ‖x‖ ∧ s / (‖x‖ ^ 2 - s ^ 2) < R ∧
      ball ((‖x‖ ^ 2 - s ^ 2)⁻¹ • x) R ⊆ B := by
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hB _ h
  have hn : ‖x‖ ^ 2 ≠ 0 := by positivity
  have hk : Tendsto (fun s : ℝ => ‖x‖ ^ 2 - s ^ 2) (𝓝 0) (𝓝 (‖x‖ ^ 2)) := by
    have : Continuous fun s : ℝ => ‖x‖ ^ 2 - s ^ 2 := by fun_prop
    simpa using this.tendsto 0
  have h₁ : Tendsto (fun s : ℝ => (‖x‖ ^ 2 - s ^ 2)⁻¹ • x) (𝓝 0) (𝓝 (flip x)) := by
    rw [flip_eq]
    exact (hk.inv₀ hn).smul_const x
  have h₂ : Tendsto (fun s : ℝ => s / (‖x‖ ^ 2 - s ^ 2)) (𝓝 0) (𝓝 0) := by
    have h := (tendsto_id (α := ℝ) (x := 𝓝 0)).div hk hn
    rwa [zero_div] at h
  have h₃ : ∀ᶠ s : ℝ in 𝓝 0, s < ‖x‖ := gt_mem_nhds (norm_pos_iff.mpr hx)
  obtain ⟨s,⟨h₄,h₅,h₆⟩,hs⟩ := ((((h₁.eventually (ball_mem_nhds _ (half_pos hε))).and
    ((h₂.eventually_lt_const (half_pos hε)).and h₃)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  refine ⟨s,ε/2,hs,h₆,h₅,(ball_subset_ball' ?_).trans hsub⟩
  have h₇ : dist ((‖x‖ ^ 2 - s ^ 2)⁻¹ • x) (flip x) < ε/2 := h₄
  linarith only [h₇]

theorem dilate_ball (t : ℝ) (x : ℂ) (ρ : ℝ) :
    (fun z => Real.exp t • z) '' ball x ρ = ball (Real.exp t • x) (Real.exp t * ρ) := by
  have h := smul_ball (Real.exp_ne_zero t) x ρ
  rwa [Real.norm_of_nonneg (Real.exp_pos t).le] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
