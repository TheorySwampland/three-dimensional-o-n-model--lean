module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Bracket
import Mathlib.Tactic.Module

/-! Ordered coordinate derivatives at an insertion center. Differentiating
a dilation identity once raises the weight by one, even when the identity
holds only as a germ at the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology ContDiff RealInnerProductSpace NNReal

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u v : Point 2 → H} {t a : ℝ}

/-- The order convention agrees with the fixed lattice derivative list. -/
def jet (I : List (Fin 3)) (u : Point 2 → H) : Point 2 → H :=
  I.foldr (fun i f x => fderiv ℝ f x (axis i)) u

theorem jet_nil (u : Point 2 → H) : jet [] u = u := rfl

theorem jet_cons (i : Fin 3) (I : List (Fin 3)) (u : Point 2 → H) :
    jet (i :: I) u = fun x => fderiv ℝ (jet I u) x (axis i) := rfl

theorem jet_snoc (i : Fin 3) (I : List (Fin 3)) (u : Point 2 → H) :
    jet (I ++ [i]) u = jet I (fun x => fderiv ℝ u x (axis i)) := by
  simp only [jet, List.foldr_append, List.foldr_cons, List.foldr_nil]

theorem jet_smooth (I : List (Fin 3)) (hu : ContDiffAt ℝ ∞ u 0) :
    ContDiffAt ℝ ∞ (jet I u) 0 := by
  induction I with
  | nil => exact hu
  | cons i I ih =>
    rw [jet_cons]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem scale_once (T : H →L[ℝ] H) (ht : 0 < t)
    (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0)
    (h : (fun x => v (t • x)) =ᶠ[𝓝 0] (fun x => t ^ (-a) • T (u x))) (i : Fin 3) :
    (fun x => fderiv ℝ v (t • x) (axis i)) =ᶠ[𝓝 0]
      (fun x => t ^ (-(a + 1)) • T (fderiv ℝ u x (axis i))) := by
  have hs : Tendsto (fun x : Point 2 => t • x) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x : Point 2 => t • x) :=
      (continuous_const (y := t)).smul continuous_id
    simpa only [smul_zero] using hc.tendsto 0
  filter_upwards [h.eventuallyEq_nhds, (hu.of_le (m := 1) (by simp)).eventually (by simp),
    hs.eventually ((hv.of_le (m := 1) (by simp)).eventually (by simp))] with x h₁ h₂ h₃
  have hl := through (h₃.differentiableAt one_ne_zero) (t • axis i)
  have hr := (T.hasFDerivAt.comp_hasDerivAt 0 (through (h₂.differentiableAt one_ne_zero)
    (axis i))).const_smul (t ^ (-a))
  have he := hl.unique (hr.congr_of_eventuallyEq (by
    have hp : Tendsto (fun s : ℝ => x + s • axis i) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using (ray_deriv x (axis i)).continuousAt.tendsto
    filter_upwards [hp.eventually h₁] with s h₄
    simpa only [smul_add, smul_comm t s, Pi.smul_apply, Function.comp_apply] using h₄))
  rw [map_smul] at he
  rw [show -(a + 1) = -1 + -a by ring, Real.rpow_add ht, Real.rpow_neg_one, mul_smul,
    ← he, inv_smul_smul₀ ht.ne']

theorem scale_jet (T : H →L[ℝ] H) (ht : 0 < t)
    (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0)
    (h : (fun x => v (t • x)) =ᶠ[𝓝 0] (fun x => t ^ (-a) • T (u x))) (I : List (Fin 3)) :
    (fun x => jet I v (t • x)) =ᶠ[𝓝 0]
      (fun x => t ^ (-(a + I.length)) • T (jet I u x)) := by
  induction I with
  | nil => simpa only [jet_nil, List.length_nil, Nat.cast_zero, add_zero] using h
  | cons i I ih =>
    simpa only [jet_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_assoc] using
      scale_once T ht (jet_smooth I hu) (jet_smooth I hv) ih i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
