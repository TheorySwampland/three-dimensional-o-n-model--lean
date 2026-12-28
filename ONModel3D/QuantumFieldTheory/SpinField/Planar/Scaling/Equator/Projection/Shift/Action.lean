module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Window
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Substitution and compact control for transported windows
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


open Set Filter MeasureTheory

variable {x : Point 2} {f : RealTest} (Δ : ℝ) (hf : Inside region f) (s : ℝ)

theorem factor_cancel (hx : x ∈ region) :
    flowFactor s (flowPoint (-s) x) = (flowFactor (-s) x)⁻¹ := by
  rw [← one_div, eq_div_iff (factor_pos (-s) hx).ne']
  simpa only [neg_neg] using factor_inverse (-s) hx

theorem undo (hx : x ∈ region) : flowPoint s (flowPoint (-s) x) = x := by
  simpa only [neg_neg] using inverse (-s) hx

theorem action_factor (hx : x ∈ region) :
    flowFactor (-s) x ^ 3 * action Δ hf s (flowPoint (-s) x) = flowFactor (-s) x ^ Δ * f x := by
  have hp := factor_pos (-s) hx
  rw [action_apply Δ hf s (moves (-s) hx), factor_cancel s hx, undo s hx,
    Real.inv_rpow hp.le, ← mul_assoc, ← div_eq_mul_inv, ← Real.rpow_natCast,
    ← Real.rpow_sub hp, show ((3 : ℕ) : ℝ) - (3 - Δ) = Δ by norm_num]

theorem action_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Point 2 → E) :
    (∫ y, action Δ hf s y • A y) =
      ∫ x, (flowFactor (-s) x ^ Δ * f x) • A (flowPoint (-s) x) := by
  have hz (y : Point 2) (hy : y ∉ region) : action Δ hf s y • A y = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy ((action_inside Δ hf s).2 h)), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    Shift.substitute (-s) (fun y => action Δ hf s y • A y)]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := region) ?_)
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem region_open.measurableSet] with x hx
    rw [smul_smul, action_factor Δ hf s hx]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hf.2 h)), mul_zero, zero_smul]

theorem action_time (x : Point 2) : Continuous (fun t => action Δ hf t x) := by
  by_cases hx : x ∈ region
  · rw [continuous_iff_continuousAt]
    intro t
    have h := (weighted_smooth Δ f (p := (t,x)) hx).continuousAt.comp (f := fun u => (u,x))
      (continuousAt_id.prodMk_nhds continuousAt_const)
    exact h.congr (Eventually.of_forall fun u => (action_apply Δ hf u hx).symm)
  · have hz : (fun t => action Δ hf t x) = fun _ => 0 := by
      funext t
      exact image_eq_zero_of_notMem_tsupport fun h => hx ((action_inside Δ hf t).2 h)
    rw [hz]
    exact continuous_const

theorem sweep {I : Set ℝ} (hi : IsCompact I) :
    ∃ (K : Set (Point 2)) (C : ℝ), IsCompact K ∧ K ⊆ region ∧ 0 ≤ C ∧
      ∀ t ∈ I, tsupport ⇑(action Δ hf t) ⊆ K ∧ ∀ x, |action Δ hf t x| ≤ C := by
  let Y := fun p : ℝ × Point 2 => flowPoint (-p.1) p.2
  let K := Y '' (I ×ˢ tsupport ⇑f)
  have hk : IsCompact K := by
    refine (hi.prod hf.1.isCompact).image_of_continuousOn ?_
    intro p hp
    exact ((ConformalFieldTheory.Ward.point_smooth (p := (-p.1,p.2))
      (denom_pos _ (hf.2 hp.2)).ne').continuousAt.comp (f := fun u : ℝ × Point 2 => (-u.1,u.2))
        (continuousAt_fst.neg.prodMk_nhds continuousAt_snd)).continuousWithinAt
  have hr : K ⊆ region := by
    rintro _ ⟨p, hp, rfl⟩
    exact moves _ (hf.2 hp.2)
  obtain ⟨C, hc⟩ := (hi.prod hk).exists_bound_of_continuousOn (f := weighted Δ f)
    (fun _ hp => (weighted_smooth Δ f (hr hp.2)).continuousAt.continuousWithinAt)
  refine ⟨K, max 0 C, hk, hr, le_max_left _ _, fun t ht => ?_⟩
  have hs : tsupport ⇑(action Δ hf t) ⊆ K := by
    refine (carried_support Δ hf t).trans ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(t, y), ⟨ht, hy⟩, rfl⟩
  refine ⟨hs, fun x => ?_⟩
  by_cases hx : x ∈ K
  · rw [action_apply Δ hf t (hr hx), ← Real.norm_eq_abs]
    exact (hc (t,x) ⟨ht, hx⟩).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), abs_zero]
    exact le_max_left _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
