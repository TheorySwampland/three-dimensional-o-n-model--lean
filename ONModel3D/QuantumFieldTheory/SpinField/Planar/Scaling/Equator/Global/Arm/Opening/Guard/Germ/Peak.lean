module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Bounded radial functions with a four-point inequality

A radial function on the punctured plane whose value is at most the mean over
the four corners of each small square is at most zero once it is bounded above
and tends to zero at infinity. The logarithm removes the origin, since a point
of the plane has no capacity. No continuity is assumed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Filter Real
open scoped Topology

variable {M : ℝ → ℝ} {C : ℝ}

/-- The logarithm is almost harmonic on the four points. -/
private theorem log_defect {x d : ℝ} (hd : 0 < d) (hx : 2 * d ≤ x) :
    4 * log x - 4 * (d / x) ^ 4 ≤
      log (x + d) + log (x - d) + 2 * log (√(x ^ 2 + d ^ 2)) := by
  have hx₀ : 0 < x := by linarith only [hd, hx]
  have hm : 0 < x - d := by linarith only [hd, hx]
  have hp : 0 < x + d := by linarith only [hd, hx]
  have hs : 0 < x ^ 2 + d ^ 2 := by positivity
  let u := (d / x) ^ 4
  have hq : d / x ≤ 1 / 2 := (div_le_iff₀ hx₀).mpr (by linarith only [hx])
  have hu₀ : 0 ≤ u := by unfold u; positivity
  have hu : u ≤ 1 / 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ d / x) hq 4
    exact h.trans (by norm_num)
  have he : (x + d) * (x - d) * (x ^ 2 + d ^ 2) = x ^ 4 * (1 - u) := by
    unfold u
    field_simp
    ring
  have hsum : log (x + d) + log (x - d) + 2 * log (√(x ^ 2 + d ^ 2)) =
      4 * log x + log (1 - u) := by
    rw [log_sqrt hs.le, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
      ← log_mul hp.ne' hm.ne', ← log_mul (mul_pos hp hm).ne' hs.ne', he,
      log_mul (by positivity) (by linarith only [hu] : 0 < 1 - u).ne', log_pow]
    norm_num
  have hl : -(4 * u) ≤ log (1 - u) := by
    have hu' : 0 < 1 - u := by linarith only [hu]
    refine le_trans ?_ (one_sub_inv_le_log_of_pos hu')
    have hi : (1 - u)⁻¹ ≤ 1 + 4 * u := (inv_le_iff_one_le_mul₀ hu').mpr (by nlinarith only [hu, hu₀])
    linarith only [hi]
  rw [hsum]
  linarith only [hl]

private theorem barrier {R x₁ ε κ η : ℝ}
    (hs : ∀ x d, 0 < d → d < x →
      4 * M x ≤ M (x + d) + M (x - d) + 2 * M (√(x ^ 2 + d ^ 2)))
    (hb : ∀ x, 0 < x → M x ≤ C) (hx₁ : 0 < x₁) (hR : 4 * x₁ ≤ R) (hκ : 0 < κ) (hη : 0 < η)
    (hfar : ∀ x, R / 2 ≤ x → M x ≤ ε) (hlow : C + κ * (log (2 * x₁) - log R) ≤ ε) :
    ∀ x, x₁ ≤ x → x ≤ R → M x + κ * (log x - log R) + η * (x ^ 2 - R ^ 2) ≤ ε := by
  let g (x : ℝ) := M x + κ * (log x - log R) + η * (x ^ 2 - R ^ 2)
  have hR₀ : 0 < R := by linarith only [hx₁, hR]
  have hlog {x : ℝ} (h₁ : x₁ ≤ x) (h₂ : x ≤ R) : κ * (log x - log R) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hκ.le
      (sub_nonpos.mpr (log_le_log (hx₁.trans_le h₁) h₂))
  have hquad {x : ℝ} (h₁ : x₁ ≤ x) (h₂ : x ≤ R) : η * (x ^ 2 - R ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hη.le
      (sub_nonpos.mpr (pow_le_pow_left₀ (hx₁.le.trans h₁) h₂ 2))
  let A := g '' Set.Icc x₁ R
  have hA : BddAbove A := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h₀ := hb x (hx₁.trans_le hx.1)
    have h₁ := hlog hx.1 hx.2
    have h₂ := hquad hx.1 hx.2
    change M x + κ * (log x - log R) + η * (x ^ 2 - R ^ 2) ≤ C
    linarith only [h₀, h₁, h₂]
  have hn : A.Nonempty := ⟨_, x₁, ⟨le_rfl, by linarith only [hx₁, hR]⟩, rfl⟩
  have hle {x : ℝ} (h₁ : x₁ ≤ x) (h₂ : x ≤ R) : g x ≤ sSup A := le_csSup hA ⟨x, ⟨h₁, h₂⟩, rfl⟩
  suffices h : sSup A ≤ ε from fun x h₁ h₂ => (hle h₁ h₂).trans h
  by_contra hG
  rw [not_le] at hG
  let d := min (x₁ / 2) (min 1 (η * x₁ ^ 4 / (2 * κ)))
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ x₁ / 2 := min_le_left _ _
  have hd₂ : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : 2 * κ * d ≤ η * x₁ ^ 4 := by
    have h : d ≤ η * x₁ ^ 4 / (2 * κ) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hmain : sSup A ≤ max ε (sSup A - η * d ^ 2 / 2) := by
    refine csSup_le hn ?_
    rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
    have hx : 0 < x := hx₁.trans_le h₁
    by_cases hc₁ : x ≤ 2 * x₁
    · refine le_max_of_le_left ?_
      have h₀ := hb x hx
      have h₃ := hquad h₁ h₂
      have h₄ := mul_le_mul_of_nonneg_left (log_le_log hx hc₁) hκ.le
      change M x + κ * (log x - log R) + η * (x ^ 2 - R ^ 2) ≤ ε
      linarith only [h₀, h₃, h₄, hlow]
    by_cases hc₂ : R / 2 ≤ x
    · refine le_max_of_le_left ?_
      have h₀ := hfar x hc₂
      have h₃ := hquad h₁ h₂
      have h₄ := hlog h₁ h₂
      change M x + κ * (log x - log R) + η * (x ^ 2 - R ^ 2) ≤ ε
      linarith only [h₀, h₃, h₄]
    rw [not_le] at hc₁ hc₂
    refine le_max_of_le_right ?_
    let ρ := √(x ^ 2 + d ^ 2)
    have hρ₂ : ρ ^ 2 = x ^ 2 + d ^ 2 := sq_sqrt (by positivity)
    have hρ₀ : 0 ≤ ρ := sqrt_nonneg _
    have hρ₁ : x ≤ ρ := (le_sqrt hx.le (by positivity)).mpr (by nlinarith only [sq_nonneg d])
    have hρ₃ : ρ ≤ x + d := (sqrt_le_left (by positivity)).mpr
      (by nlinarith only [mul_pos hx hd])
    have ht := hs x d hd (by linarith only [hc₁, hd₁, hx₁])
    have hu := hle (x := x + d) (by linarith only [h₁, hd]) (by linarith only [hc₂, hd₁, hR, hR₀])
    have hv := hle (x := x - d) (by linarith only [hc₁, hd₁, hx₁]) (by linarith only [h₂, hd])
    have hw := hle (x := ρ) (h₁.trans hρ₁) (by linarith only [hc₂, hd₁, hρ₃, hR, hR₀])
    have hl := mul_le_mul_of_nonneg_left
      (log_defect hd (by linarith only [hc₁, hd₁, hx₁] : 2 * d ≤ x)) hκ.le
    have hsmall : κ * (4 * (d / x) ^ 4) ≤ 2 * (η * d ^ 2) := by
      have hx₄ : x₁ ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ hx₁.le h₁ 4
      have he : κ * (4 * (d / x) ^ 4) = 2 * d ^ 2 * (2 * κ * d ^ 2) / x ^ 4 := by
        field_simp
        ring
      rw [he, div_le_iff₀ (by positivity)]
      have h₃ : 2 * κ * d ^ 2 ≤ η * x ^ 4 := by
        have h₄ : 2 * κ * d ^ 2 ≤ 2 * κ * d :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hd, hd₂]) (by positivity)
        exact (h₄.trans hd₃).trans (mul_le_mul_of_nonneg_left hx₄ hη.le)
      nlinarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2 * d ^ 2)]
    change M (x + d) + κ * (log (x + d) - log R) + η * ((x + d) ^ 2 - R ^ 2) ≤ _ at hu
    change M (x - d) + κ * (log (x - d) - log R) + η * ((x - d) ^ 2 - R ^ 2) ≤ _ at hv
    change M ρ + κ * (log ρ - log R) + η * (ρ ^ 2 - R ^ 2) ≤ _ at hw
    change M x + κ * (log x - log R) + η * (x ^ 2 - R ^ 2) ≤ _
    rw [hρ₂] at hw
    change _ ≤ κ * (log (x + d) + log (x - d) + 2 * log ρ) at hl
    change _ ≤ M (x + d) + M (x - d) + 2 * M ρ at ht
    linarith only [ht, hu, hv, hw, hl, hsmall]
  have hpos : 0 < η * d ^ 2 / 2 := by positivity
  rcases le_max_iff.mp hmain with h | h
  · exact (h.trans_lt hG).false
  · linarith only [h, hpos]

/-- The maximum principle on the punctured plane for radial functions. -/
theorem nonpos_of_four (hb : ∀ x, 0 < x → M x ≤ C) (hz : Tendsto M atTop (𝓝 0))
    (hs : ∀ x d, 0 < d → d < x →
      4 * M x ≤ M (x + d) + M (x - d) + 2 * M (√(x ^ 2 + d ^ 2)))
    {r : ℝ} (hr : 0 < r) : M r ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hz.eventually (ge_mem_nhds (half_pos hε)))
  let R := max (2 * T) (2 * r)
  have hR : 2 * r ≤ R := le_max_right _ _
  have hR₀ : 0 < R := by linarith only [hr, hR]
  have hfar (x : ℝ) (hx : R / 2 ≤ x) : M x ≤ ε / 2 :=
    hT x (by linarith only [hx, le_max_left (2 * T) (2 * r), (rfl : R = max (2 * T) (2 * r))])
  let L := log R - log r
  have hL : 0 ≤ L := sub_nonneg.mpr (log_le_log hr (by linarith only [hr, hR]))
  let κ := ε / (4 * (L + 1))
  let η := ε / (4 * R ^ 2)
  have hκ : 0 < κ := by unfold κ; positivity
  have hη : 0 < η := by unfold η; positivity
  have hκL : κ * L ≤ ε / 4 := by
    have h : κ * (4 * (L + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h, hκ, hL]
  have hηR : η * R ^ 2 = ε / 4 := by
    unfold η
    field_simp
  have hlim : Tendsto (fun x : ℝ => C + κ * (log (2 * x) - log R)) (𝓝[>] 0) atBot := by
    have h₂ : Tendsto (fun x : ℝ => 2 * x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h := (continuous_const_mul (2 : ℝ)).tendsto (0 : ℝ)
        rw [mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact mul_pos two_pos hx
    exact tendsto_atBot_add_const_left _ _ ((tendsto_atBot_add_const_right _ (-log R)
      (tendsto_log_nhdsGT_zero.comp h₂)).const_mul_atBot hκ)
  obtain ⟨x₁, ⟨hx₁, hx₂⟩, hx₃⟩ := ((eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by positivity : (0 : ℝ) < r / 2)))).and
      (hlim.eventually_le_atBot (ε / 2))).exists
  have hx₀ : 0 < x₁ := hx₁
  have hx₄ : x₁ ≤ r / 2 := hx₂
  have h := barrier (ε := ε / 2) hs hb hx₀ (by linarith only [hx₄, hR]) hκ hη hfar hx₃ r
    (by linarith only [hx₄, hr]) (by linarith only [hr, hR])
  have hrr : 0 ≤ η * r ^ 2 := by positivity
  change _ ≤ _ at h
  have he : κ * (log r - log R) = -(κ * L) := by unfold L; ring
  rw [he, mul_sub η, hηR] at h
  linarith only [h, hκL, hrr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
