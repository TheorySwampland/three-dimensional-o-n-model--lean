module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial.Shortfall
import Mathlib.Tactic.Linarith

/-! Remove the sign in the reverse comparison on an enlarged time window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Radial

/-- One compactly supported nonnegative time test equal to one on
the given window, with support in the next integer window. -/
def test (a : ℕ) (s : ℝ) := cutoff (2 * (a + 1)) 1 (s + (a + 1))

theorem test_smooth (a : ℕ) : ContDiff ℝ 1 (test a) :=
  (cutoff_smooth _ _).comp (contDiff_id.add contDiff_const)

theorem test_range (a : ℕ) (s : ℝ) : test a s ∈ Icc 0 1 :=
  cutoff_range _ _ _

theorem test_one {a : ℕ} {s : ℝ} (hs : s ∈ band a) : test a s = 1 := by
  have hl : 1 ≤ s + (a + 1) := by linarith only [hs.1]
  have hu : 1 ≤ 2 * (a + 1) - (s + (a + 1)) := by linarith only [hs.2]
  simp only [test, cutoff, Nat.cast_one, one_mul,
    Real.smoothTransition.one_of_one_le hl, Real.smoothTransition.one_of_one_le hu]

theorem test_support (a : ℕ) : Function.support (test a) ⊆ band (a + 1) := by
  intro s hs
  have hh : s + (a + 1) ∈ Function.support (cutoff (2 * (a + 1)) 1) := hs
  have ht := cutoff_support _ _ (subset_tsupport _ hh)
  simp only [band, Nat.cast_add, Nat.cast_one]
  exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩

theorem test_compact (a : ℕ) : HasCompactSupport (test a) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (test_support a)

private theorem compare {w : ℝ} (hw : w ∈ Icc 0 1) (g f : ℝ) :
    w * |g - f| ≤ w * (g - f) + 2 * max (f - g) 0 := by
  rcases le_total f g with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), mul_zero, add_zero]
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr h) hw.2]

/-- A one-sided signed reading on a slightly larger window, together
with the negative part there, controls the full local L¹ error. -/
theorem mass_le {a : ℕ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (band (a + 1))) (hg : IntegrableOn g (band (a + 1))) :
    mass a (fun s => g s - f s) ≤
      (∫ s, test a s * (g s - f s)) + 2 * shortfall (a + 1) f g := by
  have hsub : band a ⊆ band (a + 1) :=
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr (Nat.le_succ a)))
      (Nat.cast_le.mpr (Nat.le_succ a))
  have hdiff : IntegrableOn (fun s => g s - f s) (band (a + 1)) := hg.sub hf
  have hnorm : IntegrableOn (fun s => |g s - f s|) (band (a + 1)) := hdiff.abs
  have hc := (test_smooth a).continuous
  have hi := IntegrableOn.continuousOn_mul hc.continuousOn hnorm isCompact_Icc
  have h₁ := IntegrableOn.continuousOn_mul hc.continuousOn hdiff isCompact_Icc
  have h₂ : IntegrableOn (fun s => 2 * max (f s - g s) 0) (band (a + 1)) :=
    (gap_integrable hf hg).const_mul _
  have he : mass a (fun s => g s - f s) = ∫ s in band a, test a s * |g s - f s| := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [test_one hs, one_mul]
  have he' : (∫ s in band (a + 1), test a s * (g s - f s)) = ∫ s, test a s * (g s - f s) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    rw [show test a s = 0 from not_ne_iff.mp (fun h => hs (test_support a h)), zero_mul]
  rw [he, ← he', shortfall, ← integral_const_mul, ← integral_add h₁ h₂]
  refine (setIntegral_mono_set hi (.of_forall fun s =>
    mul_nonneg (test_range a s).1 (abs_nonneg _)) hsub.eventuallySubset).trans ?_
  exact setIntegral_mono_on hi (h₁.add h₂) measurableSet_Icc
    (fun s _ => compare (test_range a s) (g s) (f s))

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
