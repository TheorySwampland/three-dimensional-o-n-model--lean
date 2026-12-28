module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Smooth.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Smooth.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Time
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Linarith

/-! One compactly supported majorant controls both the translated
integrand and its derivative on a full neighborhood of the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

namespace Smooth

theorem radii {φ : ℝ → ℝ} (ht : Time φ) (hd : ContDiff ℝ 1 φ) :
    ∃ L : ℝ, 0 < L ∧ ∃ D : ℝ, 0 ≤ D ∧
      (∀ s, |φ s| ≤ D ∧ |deriv φ s| ≤ D) ∧
      (∀ s, L < |s| → φ s = 0 ∧ deriv φ s = 0) := by
  have hs : IsCompact (tsupport φ) := ht.compact
  obtain ⟨L, hl, he⟩ := hs.isBounded.exists_pos_norm_lt
  obtain ⟨C, hc⟩ := hs.exists_bound_of_continuousOn ht.continuous.continuousOn
  obtain ⟨E, hk⟩ := hs.exists_bound_of_continuousOn hd.continuous_deriv_one.continuousOn
  have ho (s : ℝ) (hs : s ∉ tsupport φ) : φ s = 0 ∧ deriv φ s = 0 :=
    ⟨Classical.byContradiction fun h => hs (subset_tsupport φ h), deriv_of_notMem_tsupport hs⟩
  let D := max 0 (max C E)
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨L, hl, D, hD, fun s => ?_, fun s h => ho s fun hm => h.not_ge ?_⟩
  · by_cases hh : s ∈ tsupport φ
    · rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact ⟨(hc s hh).trans ((le_max_left C E).trans (le_max_right _ _)),
        (hk s hh).trans ((le_max_right C E).trans (le_max_right _ _))⟩
    · rw [(ho s hh).1, (ho s hh).2, abs_zero]
      exact ⟨hD, hD⟩
  · exact (Real.norm_eq_abs _).symm.trans_le (he _ hm).le

end Smooth

open Smooth

variable {Ω : Type*} [MeasurableSpace Ω] {M : ℝ → ℝ → ℝ → ℝ}
  {B R p : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {x y : Ω → ℝ} {φ : ℝ → ℝ}

theorem Label.dominated (h : Label M B μ x y R) (ht : Time φ) (hd : ContDiff ℝ 1 φ)
    (hp : 0 < p) {w : ℝ × ℝ} (hz : Real.exp w.2 < B) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ᶠ v in 𝓝 w, Real.exp v.2 < B ∧ ∀ u : ℝ,
      ‖kernel φ (table M p μ x y) v u‖ ≤ g u ∧
      ‖gradient φ (table M p μ x y) (price M p μ x y) v u‖ ≤ g u := by
  obtain ⟨L, hl, D, hd₀, hb, he⟩ := Smooth.radii ht hd
  let T := L + (|w.1| + 1)
  have hT : 0 ≤ T := add_nonneg hl.le (add_nonneg (abs_nonneg _) zero_le_one)
  obtain ⟨C, hc, hh⟩ := h.bounds hp hT (|w.2| + 1)
  let g := (Icc (-T) T).indicator (fun _ => D * C + C * D)
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  refine ⟨g, hg, ?_⟩
  filter_upwards [continuous_fst.abs.continuousAt.eventually
      (gt_mem_nhds (lt_add_one |w.1|)),
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |w.2|)),
    (Real.continuous_exp.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds hz)] with v hv₁ hv₂ hv
  refine ⟨hv, fun u => ?_⟩
  by_cases hu : u ∈ Icc (-T) T
  · have hs := hh u (abs_le.mpr hu) v.2 (le_of_lt hv₂) (le_of_lt hv)
    have ht' := hb (u - v.1)
    rw [show g u = D * C + C * D from indicator_of_mem hu _]
    refine ⟨?_, (gradient_norm _ _ _ _ _).trans (add_le_add
      (mul_le_mul ht'.1 hs.2 (abs_nonneg _) hd₀)
      (mul_le_mul hs.1 ht'.2 (abs_nonneg _) hc))⟩
    rw [kernel, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul ht'.1 hs.1 (abs_nonneg _) hd₀).trans
      (le_add_of_nonneg_right (mul_nonneg hc hd₀))
  · have hu' : T < |u| := lt_of_not_ge (fun hh => hu (abs_le.mp hh))
    have hl' : L < |u - v.1| := by
      change |v.1| < |w.1| + 1 at hv₁
      unfold T at hu'
      linarith only [hv₁, hu', abs_sub_abs_le_abs_sub u v.1]
    obtain ⟨hf, hf'⟩ := he _ hl'
    rw [show g u = 0 from indicator_of_notMem hu _]
    refine ⟨?_, (gradient_norm _ _ _ _ _).trans ?_⟩
    · rw [kernel, hf, zero_mul, norm_zero]
    · rw [hf, hf', abs_zero, zero_mul, mul_zero, add_zero]

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
