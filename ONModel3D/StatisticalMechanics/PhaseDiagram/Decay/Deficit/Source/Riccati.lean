module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A moment generating function whose first moment is paid by the square root of the
second one cannot leave a fixed scale: the logarithmic derivative would solve a
Riccati inequality and explode. This replaces the step from the variance to the
exponential moment in cascade/tilt.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

variable {Φ m n : ℝ → ℝ} {r t : ℝ}

/-- The first moment `m` and the second moment `n` of an exponential weight of the mass
`Φ`, controlled at the scale `r`. -/
structure Paid (Φ m n : ℝ → ℝ) (r : ℝ) : Prop where
  scale : 0 < r
  pos : ∀ t, 0 < Φ t
  one : Φ 0 = 1
  first : ∀ t, HasDerivAt Φ (m t) t
  second : ∀ t, HasDerivAt m (n t) t
  bound : ∀ t, 0 ≤ t → 3 * m t ≤ t * (r ^ 2 * Φ t + r * √(Φ t * (8 * n t + r ^ 2 / 4 * Φ t)))

namespace Paid

theorem ratio (h : Paid Φ m n r) (t : ℝ) :
    HasDerivAt (fun t => m t / Φ t) (n t / Φ t - (m t / Φ t) ^ 2) t := by
  have h1 := (h.second t).div (h.first t) (h.pos t).ne'
  refine h1.congr_deriv ?_
  have := (h.pos t).ne'
  field_simp

/-- Above the scale the logarithmic derivative grows faster than fourteen squares. -/
theorem growth (h : Paid Φ m n r) (ht : 0 ≤ t) (ht' : t ≤ 1 / (4 * r)) (hm : r ≤ m t / Φ t) :
    14 * (m t / Φ t) ^ 2 < n t / Φ t - (m t / Φ t) ^ 2 := by
  have hr := h.scale
  have hΦ := h.pos t
  have h1 := h.bound t ht
  set ψ := m t / Φ t with hψ
  set u := n t / Φ t with hu
  have em : m t = ψ * Φ t := by rw [hψ]; field_simp
  have en : n t = u * Φ t := by rw [hu]; field_simp
  have h2 : √(Φ t * (8 * n t + r ^ 2 / 4 * Φ t)) = Φ t * √(8 * u + r ^ 2 / 4) := by
    rw [en, show Φ t * (8 * (u * Φ t) + r ^ 2 / 4 * Φ t) = Φ t ^ 2 * (8 * u + r ^ 2 / 4) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΦ.le]
  rw [h2, em] at h1
  set w := √(8 * u + r ^ 2 / 4) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have h3 : 3 * ψ ≤ t * (r ^ 2 + r * w) := by
    refine le_of_mul_le_mul_right ?_ hΦ
    linarith
  have h4 : t * r ≤ 1 / 4 := by
    calc t * r ≤ 1 / (4 * r) * r := mul_le_mul_of_nonneg_right ht' hr.le
      _ = 1 / 4 := by field_simp
  have h5 : 12 * ψ ≤ r + w := by
    have : t * (r ^ 2 + r * w) = t * r * (r + w) := by ring
    rw [this] at h3
    have := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ r + w)
    linarith
  have h6 : 11 * ψ ≤ w := by linarith
  have h7 : 0 < ψ := hr.trans_le hm
  have h8 : 0 < 8 * u + r ^ 2 / 4 := Real.sqrt_pos.mp (by linarith : 0 < w)
  have h9 : (11 * ψ) ^ 2 ≤ 8 * u + r ^ 2 / 4 := by
    rw [← Real.sq_sqrt h8.le]
    exact pow_le_pow_left₀ (by positivity) h6 2
  have h10 : r ^ 2 ≤ ψ ^ 2 := pow_le_pow_left₀ hr.le hm 2
  have h11 : 0 < ψ ^ 2 := by positivity
  nlinarith

theorem ratio_le (h : Paid Φ m n r) (ht : 0 ≤ t) (ht' : t ≤ 1 / (8 * r)) : m t / Φ t ≤ r := by
  have hr := h.scale
  by_contra! hlt
  have hc : Continuous fun t => m t / Φ t :=
    continuous_iff_continuousAt.mpr fun t => (h.ratio t).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t) (b := t + 1 / (14 * r))).exists_bound_of_continuousOn
    hc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t ⟨le_rfl, by
    have : 0 ≤ 1 / (14 * r) := by positivity
    linarith⟩)
  let q := C + r + 1
  have hq : 0 < q := by positivity
  have hrq : r < q := by unfold q; linarith
  let b := t + (1 / r - 1 / q) / 14
  have hinv : 1 / q < 1 / r := one_div_lt_one_div_of_lt hr hrq
  have hb : t ≤ b := by unfold b; linarith
  have hb' : b ≤ t + 1 / (14 * r) := by
    have h1 : 1 / (14 * r) = 1 / r / 14 := by field_simp
    have h2 : 0 < 1 / q := by positivity
    unfold b
    rw [h1]
    linarith
  have hb4 : b ≤ 1 / (4 * r) := by
    have h1 : 1 / (14 * r) ≤ 1 / (8 * r) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / (4 * r) = 1 / (8 * r) + 1 / (8 * r) := by field_simp; norm_num
    linarith
  let d (s : ℝ) := 1 / r - 14 * (s - t)
  have hd (s : ℝ) (hs : s ≤ b) : 1 / q ≤ d s := by
    unfold d b at *
    linarith
  have hd0 (s : ℝ) (hs : s ≤ b) : 0 < d s := lt_of_lt_of_le (by positivity) (hd s hs)
  have hder (s : ℝ) (hs : s ≤ b) : HasDerivAt (fun s => (d s)⁻¹) (14 * ((d s)⁻¹) ^ 2) s := by
    have h1 : HasDerivAt d (-14) s := by
      have := ((hasDerivAt_id s).sub_const t).const_mul 14 |>.const_sub (1 / r)
      exact this.congr_deriv (by norm_num)
    refine (h1.fun_inv (hd0 s hs).ne').congr_deriv ?_
    rw [inv_pow]
    field_simp
  have hcomp := image_le_of_deriv_right_lt_deriv_boundary' (a := t) (b := b)
    (f := fun s => (d s)⁻¹) (f' := fun s => 14 * ((d s)⁻¹) ^ 2)
    (B := fun s => m s / Φ s) (B' := fun s => n s / Φ s - (m s / Φ s) ^ 2)
    (fun s hs => (hder s hs.2).continuousAt.continuousWithinAt)
    (fun s hs => (hder s hs.2.le).hasDerivWithinAt)
    (by
      have : d t = 1 / r := by simp [d]
      simp only [this, one_div, inv_inv]
      exact hlt.le) hc.continuousOn (fun s _ => (h.ratio s).hasDerivWithinAt)
    (fun s hs he => by
      have h1 : r ≤ (d s)⁻¹ := by
        rw [le_inv_comm₀ hr (hd0 s hs.2.le), ← one_div]
        unfold d
        linarith [hs.1]
      rw [he] at h1 ⊢
      exact h.growth (ht.trans hs.1) (hs.2.le.trans hb4) h1)
  have h1 := hcomp (x := b) ⟨hb, le_rfl⟩
  have h2 : d b = 1 / q := by unfold d b; ring
  simp only [h2, one_div, inv_inv] at h1
  have h3 := (le_abs_self _).trans (hC b ⟨hb, hb'⟩)
  unfold q at h1
  linarith

/-- The exponential moment stays bounded up to a fixed multiple of the scale. -/
theorem mass_le (h : Paid Φ m n r) (ht : 0 ≤ t) (ht' : t ≤ 1 / (8 * r)) :
    Φ t ≤ Real.exp (r * t) := by
  let g (s : ℝ) := Φ s * Real.exp (-(r * s))
  have hg (s : ℝ) : HasDerivAt g ((m s - r * Φ s) * Real.exp (-(r * s))) s := by
    have h1 : HasDerivAt (fun s => Real.exp (-(r * s))) (Real.exp (-(r * s)) * -r) s := by
      have := ((hasDerivAt_id s).const_mul r).neg.exp
      simpa using this
    refine ((h.first s).mul h1).congr_deriv ?_
    ring
  have h1 : AntitoneOn g (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s _ => (hg s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hg s).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have := (div_le_iff₀ (h.pos s)).mp (h.ratio_le hs.1.le (hs.2.le.trans ht'))
    linarith
  have h2 := h1 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [g, h.one, mul_zero, Real.exp_zero, Real.exp_neg, inv_one, mul_one] at h2
  rwa [← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h2

end Paid

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
