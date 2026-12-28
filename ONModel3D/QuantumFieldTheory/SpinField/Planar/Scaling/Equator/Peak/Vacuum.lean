module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Physical
import Mathlib.Tactic.Positivity

/-! Both spherical asymptotics and the coefficient of the limiting
exchange term. The weak-source radial profile, the rescaled profile
on the plane, and the flat reference use the same vacuum norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum

open Filter Real Set MeasureTheory
open scoped Topology

variable {d U K c η : ℝ} {I e l R g : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}

/-- The two shell estimates give vanishing errors in the exact units
of the finite-part calculation. -/
theorem shell_limit (hl : Tendsto l atTop atTop) (hr : Tendsto R atTop atTop)
    (he : Tendsto e atTop (𝓝 0)) (hK : 0 ≤ K) (hc : 0 < c) (hη : 0 < η)
    (h₀ : ∀ r ∈ Ioc (0 : ℝ) 1, |g r - U ^ 2 / r ^ 6| ≤ K * r ^ (η - 5))
    (h : ∀ᶠ T in atTop, Shell (G T) g (l T) (R T) K c η ∧
      Tendsto (stereographic (l T) (G T) U) (𝓝[>] 0) (𝓝 (I T - e T))) :
    Tendsto (fun T => I T - coefficient g U * l T) atTop (𝓝 0) := by
  have hp := hl.eventually_gt_atTop 0
  obtain ⟨T, hT, ht, _⟩ := (hp.and h).exists
  apply strong_source hp ((ht.plane hT hK hc hη).tendsto_planar hη h₀) _ he
    (F := G)
  · have hb := (tendsto_const_nhds (x := K * ∫ r in Ioi (0 : ℝ), exp (-c * r))).div_atTop hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [hp] with t hp'
      exact div_nonneg (integral_nonneg fun r => by unfold sixth; positivity) hp'.le
    · filter_upwards [hp, h] with t hp' h'
      exact div_le_div_of_nonneg_right (h'.1.high_le hp' hK hc hη) hp'.le
  · have hb := ((tendsto_exp_neg_atTop_nhds_zero.comp
      (hr.const_mul_atTop (half_pos hc))).const_mul K).mul_const
        (∫ r in Ioi (0 : ℝ), majorant c η r)
    rw [mul_zero, zero_mul] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [hp] with t hp'
      exact mul_nonneg hp'.le (integral_nonneg fun r => by unfold fourth; positivity)
    · filter_upwards [hp, h] with t hp' h'
      simpa only [neg_mul, Function.comp_apply] using h'.1.fourth_le hp' hK hc hη
  · exact (hp.and h).mono fun _ ht' => ⟨ht'.2.1.plane ht'.1 hK hc hη, ht'.2.2⟩

/-- Supply the spherical input to `Curvature.Physical` using pointwise
weak-source convergence, the contact bound and the strong-source
comparison in the rescaled planar chart. -/
theorem pairing (hd : 0 < d) (hI : ∀ T > 0, DifferentiableAt ℝ I T)
    (hK : 0 ≤ K) (hη : η ∈ Ioc 0 1) (hc : 0 < c)
    (hw : ∀ᶠ T in 𝓝[>] (0 : ℝ), Collision (F T) U K η ∧
      Tendsto (cut U (F T)) (𝓝[>] 0) (𝓝 (I T)))
    (hf : ∀ r ∈ Ioo (0 : ℝ) 2, Tendsto (fun T => F T r) (𝓝[>] 0) (𝓝 (U ^ 2 / r ^ 6)))
    (hr : Tendsto R atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (h₀ : ∀ r ∈ Ioc (0 : ℝ) 1, |g r - U ^ 2 / r ^ 6| ≤ K * r ^ (η - 5))
    (hs : ∀ᶠ T in atTop, Shell (G T) g (T ^ (1 / d)) (R T) K c η ∧
      Tendsto (stereographic (T ^ (1 / d)) (G T) U) (𝓝[>] 0) (𝓝 (I T - e T))) :
    Curvature.Pairing I d U :=
  ⟨hd, hI, weak_source hK hη hw hf, coefficient g U,
    shell_limit (tendsto_rpow_atTop (one_div_pos.mpr hd)) hr he hK hc hη.1 h₀ hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum
