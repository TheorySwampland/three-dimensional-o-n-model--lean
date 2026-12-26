module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Slope
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Defect
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A quadratic version of the square-root estimate of probe.md (4). Applying
Young's inequality before integrating controls `B(u)/(t+u)` along the segment
`0 ≤ u ≤ t`. The integral of the deficit is bounded by `t` times the row loss.
This avoids differentiating a square root at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

theorem quadratic_slope {B a d : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d) (h : a^2 ≤ 4*B*d) (q : ℝ) :
    a * q - B ≤ q^2 * d := by
  have he : (a*q)^2 ≤ (B + q^2*d)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg q), sq_nonneg (B-q^2*d)]
  linarith only [le_abs_self (a*q), abs_le_of_sq_le_sq he (by positivity)]

theorem quadratic_gain {B R : ℝ → ℝ} {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 < t) (hB : Continuous B) (hR : Continuous R)
    (h : ∀ u ∈ Set.Ioo (0 : ℝ) t, ∃ a d : ℝ,
      HasDerivAt B a u ∧ HasDerivAt R (-d/u) u ∧
      0 ≤ B u ∧ 0 ≤ d ∧ a^2 ≤ 4 * B u * d * c) :
    B t ≤ 2 * B 0 + 2 * c * t^2 * (R 0 - R t) := by
  let F (u : ℝ) := B u / (t + u) + c * t * R u
  have hF : ContinuousOn F (Set.Icc 0 t) :=
    (hB.continuousOn.div (continuous_const.add continuous_id).continuousOn
      (fun u (hu : u ∈ Set.Icc (0 : ℝ) t) => (add_pos_of_pos_of_nonneg ht hu.1).ne')).add
      (hR.const_mul (c*t)).continuousOn
  have hs (u : ℝ) (hu : u ∈ interior (Set.Icc (0 : ℝ) t)) :
      DifferentiableAt ℝ F u ∧ deriv F u ≤ 0 := by
    rw [interior_Icc] at hu
    obtain ⟨a,d,ha,hd,hp,hq,he⟩ := h u hu
    have htu := add_pos ht hu.1
    have df := (ha.fun_div ((hasDerivAt_id' u).const_add t) htu.ne').fun_add (hd.const_mul (c*t))
    refine ⟨df.differentiableAt, ?_⟩
    unfold F
    rw [df.deriv, mul_one]
    have hg : (a * (t+u) - B u) / (t+u)^2 ≤ d*c := by
      rw [div_le_iff₀ (sq_pos_of_pos htu), mul_comm (d*c)]
      exact quadratic_slope hp (mul_nonneg hq hc) (by rw [← mul_assoc]; exact he) _
    have h' : c*t * (-d/u) ≤ -(d*c) := by
      rw [← mul_div_assoc, div_le_iff₀ hu.1]
      nlinarith only [mul_le_mul_of_nonneg_left hu.2.le (mul_nonneg hq hc)]
    linarith only [hg,h']
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) t) hF
    (fun u hu => (hs u hu).1.differentiableWithinAt) fun u hu => (hs u hu).2
  have he := hm (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht.le
  simp only [F, add_zero, ← two_mul] at he
  field_simp at he
  linarith only [he]

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {b : V → ℝ} {t : ℝ}

def gap (b : V → ℝ) (t : ℝ) (x : V) := A.source b x - row A b x t

theorem gap_nonneg (hb : ∀ y, 0 ≤ b y) (ht : 0 ≤ t) (x : V) :
    0 ≤ gap A b t x := sub_nonneg.mpr (row_le_source A hb x ht)

theorem source_nonneg (hb : ∀ y, 0 ≤ b y) (x : V) : 0 ≤ A.source b x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hb y) (K_nonneg A x y)

theorem mixed_gain (hb : ∀ y, 0 ≤ b y) (ht : 0 < t) (x y : V) :
    mixed A (t • b) x y ≤ 4 * A.K x y + 4 * A.source b y * t^2 * gap A b t x := by
  have h := quadratic_gain (mul_nonneg zero_le_two (source_nonneg A hb y)) ht
    (continuous_mixed A b x y) (continuous_row A b x) (by
      intro u hu
      exact ⟨_, _, (mixed_slope A b x y hu.1).differentiableAt.hasDerivAt,
        row_deriv A b x hu.1, mixed_nonneg A _ x y, loss_nonneg A hb x u,
        mixed_deriv_sq A hb x y hu.1⟩)
  have h0 : mixed A ((0:ℝ) • b) x y = 2 * A.K x y := by
    rw [zero_smul, mixed, defect_zero, sub_zero, Frame.K]
  have hr : row A b x 0 = A.source b x := by simp [row, Frame.source, Frame.K]
  rw [h0, hr] at h
  unfold gap
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
