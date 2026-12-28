module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Profile

/-! # One fixed test dominates all translated value and velocity profiles -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open scoped Topology ContDiff
open QFTInfra.CFT NonGaussian


open Metric

theorem exists_dominating {K : Set (Point 2)} (hK : IsCompact K) :
    ∃ f : RealTest, HasCompactSupport ⇑f ∧ ∀ b : Spacing, b.val ≤ 1 →
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ y ∈ K, ∀ x : Point 2,
        |t^4 * profile b t (x - y)| ≤ f x ∧
        ∀ i : Fin 3, |(-t^4) * axisDerivative i (profile b t) (x - y)| ≤ f x := by
  let L : Set (Point 2) := cthickening 1 (closedBall 0 7)
  have hL : IsCompact L := (isCompact_closedBall _ _).cthickening
  let U := (fun p : Point 2 × Point 2 => p.1 + p.2) '' (L ×ˢ K)
  have hU : IsCompact U := (hL.prod hK).image (by fun_prop)
  obtain ⟨R, hR, hu⟩ := hU.isBounded.exists_pos_norm_le
  let φ : ContDiffBump (0 : Point 2) := ⟨R, R + 1, hR, lt_add_one R⟩
  obtain ⟨C, hC, he⟩ := scaled_profile
  let f := fun x => C * φ x
  have hs : ContDiff ℝ ∞ f := contDiff_const.mul φ.contDiff
  have hc : HasCompactSupport f := φ.hasCompactSupport.mul_left
  refine ⟨hc.toSchwartzMap hs, hc, fun b hb t ht ht' y hy x => ?_⟩
  have h (g : RealTest) (hg : tsupport ⇑g ⊆ L)
      (hg' : |t^4 * g (x-y)| ≤ C) : |t^4 * g (x-y)| ≤ f x := by
    by_cases hx : x - y ∈ L
    · have hm : x ∈ U := ⟨(x - y, y), ⟨hx, hy⟩, sub_add_cancel ..⟩
      have hw : φ x = 1 := φ.one_of_mem_closedBall (by
        rw [mem_closedBall, dist_zero_right]; exact hu x hm)
      rwa [show f x = C by unfold f; rw [hw, mul_one]]
    rw [image_eq_zero_of_notMem_tsupport (fun hv => hx (hg hv)), mul_zero, abs_zero]
    exact mul_nonneg hC.le φ.nonneg
  have hh := profile_support b hb ht ht'
  refine ⟨h _ hh (he b t ht ht' (x-y)).1, fun i => ?_⟩
  rw [neg_mul, abs_neg]
  exact h _ ((tsupport_axisDerivative_subset i _).trans hh) ((he b t ht ht' (x-y)).2 i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
