module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Scale
import Mathlib.Tactic.Linarith

/-! The two allowances in the physical amplitude give a common lower
bound at all rates. The logarithmic radius interval stays in the visit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Real Set Peak Peak.Curvature Selection.Speed

variable {β K t₀ r L R t x : ℝ} {b : ℝ → ℝ} {g : Control}

theorem amplitude_bounds (hg : K+2 ≤ g.C) (hβ : 0 < β)
    (hb : ∀ s ≥ t₀, 0 ≤ b s) (hK : ∀ s ≥ t₀, b s ≤ K)
    (ht : 1 ≤ t) (hl : L ≤ t) (hu : t ≤ R) (hr : r ∈ Ioc 0 g.c) :
    amplitude b t₀ β r L R t ∈ Icc (exp (-scale β L R t)) g.C := by
  constructor
  · refine le_trans ?_ (le_add_of_nonneg_left (exponential_nonneg hr.1.le hb hK t))
    unfold sigma scale
    rcases le_total (t ^ (β+β)) (min (t-L) (R-t)) with h | h
    · rw [min_eq_left h]
      refine le_add_of_le_of_nonneg ?_ (exp_pos _).le
      exact exp_le_exp.mpr (neg_le_neg (rpow_le_rpow_of_exponent_le ht
        (le_add_of_nonneg_right hβ.le)))
    rw [min_eq_right h]
    refine le_add_of_nonneg_of_le (error_pos ..).le ?_
    rw [boundary,neg_mul,exp_le_exp,neg_le_neg_iff]
    exact mul_le_of_le_one_left (le_min (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)) (g.rate_le hr)
  · unfold amplitude sigma
    linarith only [hg,exponential_le hr.1.le hb hK t,error_le_one (zero_le_one.trans ht) β,
      boundary_le_one hr.1.le hl hu]

theorem step_time (hx : x ∈ Icc (-scale β L R t) (scale β L R t)) : x+t ∈ Icc L R := by
  have hl : scale β L R t ≤ t-L := (min_le_right ..).trans (min_le_left ..)
  have hu : scale β L R t ≤ R-t := (min_le_right ..).trans (min_le_right ..)
  exact ⟨by linarith only [hx.1,hl],by linarith only [hx.2,hu]⟩

theorem step_room (g : Control) (hβ : 0 < β) :
    ∃ T : ℝ, ∀ t ≥ T, ∀ L R : ℝ, g.span/g.c ≤ t-L → g.span/g.c ≤ R-t →
      g.span ≤ g.c * scale β L R t := by
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (add_pos hβ hβ)).eventually_ge_atTop (g.span / g.c))
  exact ⟨T,fun t ht _ _ hl hu => (div_le_iff₀' g.rate).mp (le_min (hT t ht) (le_min hl hu))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
