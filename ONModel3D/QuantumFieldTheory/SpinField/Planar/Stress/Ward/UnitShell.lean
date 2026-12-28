module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Remainder

/-! Rescaling a single magnetic shell to the fixed unit annulus. The factor
from the affine velocity cancels the scale of the cutoff derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux

open QFTInfra.CFT
open StressTensor.Charge (Window)

variable {n k : ℕ} {u : Point 2}

def unitPartial (a : Fin 3) (u : Point 2) := fderiv ℝ (gate 0 0) u (Pi.single a 1)

def unitShell : Set (Point 2) := tsupport (fderiv ℝ (gate 0 0))

theorem unitShell_compact : IsCompact unitShell :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    ((gate_derivative_support 0 0).trans Set.sdiff_subset)

theorem unitShell_bounds (hu : u ∈ unitShell) :
    1 ≤ radius u ∧ ‖u‖ ≤ 2 ∧ u ≠ 0 := by
  obtain ⟨hb, hn⟩ := gate_derivative_support 0 0 hu
  refine ⟨?_, ?_, hn⟩
  · simpa [width] using gate_derivative_inner (k := 0) (p := 0) hu
  simpa [width] using Metric.mem_closedBall.mp hb

theorem gate_scaled (k : ℕ) (p u : Point 2) (a : Fin 3) :
    width k * fderiv ℝ (gate k p) (p + width k • u) (Pi.single a 1) = unitPartial a u := by
  let H := fun z : Point 2 => p + width k • z
  have hH : HasFDerivAt H (width k • ContinuousLinearMap.id ℝ (Point 2)) u :=
    ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul (width k)).const_add p
  have he : gate k p ∘ H = gate 0 0 := by
    funext z
    rw [Function.comp_apply, gate_rescale, show H z = p + width k • z from rfl,
      add_sub_cancel_left, width, smul_inv_smul₀ (by positivity)]
  have h := ((gate_smooth k p).differentiable (by simp) (H u)).hasFDerivAt.comp u hH
  rw [he] at h
  rw [unitPartial, h.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

def innerGate (r : ℝ) : ℝ := Real.smoothTransition (r-1)

theorem innerGate_smooth : ContDiff ℝ ∞ innerGate :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem unitPartial_eq (a : Fin 3) (u : Point 2) :
    unitPartial a u = deriv innerGate (radius u ^ 2) * (2 * u a) := by
  have he : gate 0 0 = (fun z => innerGate (radius z ^ 2)) := by
    funext z
    simp [gate, radialCut, innerGate]
  rw [unitPartial, he]
  exact Window.radial_partial innerGate_smooth u a

def scaledEntry (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2) (y : Config 2 n)
    (i : Fin n) (a b : Fin 3) (k : ℕ) (u : Point 2) : ℝ :=
  width k ^ 3 * entry G l y a b (y i + width k • u)

def affineDensity (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2) (y : Config 2 n)
    (i : Fin n) (a b : Fin 3) (k : ℕ) (u : Point 2) : ℝ :=
  (∑ t, scaledEntry G l y i t b k u * unitPartial t u) * u a

theorem affineDensity_eq (G : ScalarStressKernel 2 (Fin 2))
    (l : Fin n → Fin 2) (y : Config 2 n) (i : Fin n) (a b : Fin 3) (k : ℕ)
    (u : Point 2) :
    affineDensity G l y i a b k u =
      width k ^ 3 * (traction G l k y i b (y i + width k • u) *
        ((y i + width k • u) - y i) a) := by
  simp only [affineDensity, scaledEntry, traction, add_sub_cancel_left, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← gate_scaled k (y i) u t]
  ring

theorem affineDensity_off (G : ScalarStressKernel 2 (Fin 2))
    (l : Fin n → Fin 2) (y : Config 2 n) (i : Fin n) (a b : Fin 3) (k : ℕ)
    (hu : u ∉ unitShell) : affineDensity G l y i a b k u = 0 := by
  have hz : fderiv ℝ (gate 0 0) u = 0 := image_eq_zero_of_notMem_tsupport hu
  simp [affineDensity, unitPartial, hz]

theorem affineDensity_continuous {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    (hg : G.IsConformal (fun _ => Δ)) {y : Config 2 n} (h : Apart k y)
    (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3) :
    Continuous (affineDensity G l y i a b k) := by
  rw [funext (affineDensity_eq G l y i a b k)]
  have hc := traction_continuous hg h l i b
  fun_prop

theorem integral_scale_shift (F : Point 2 → ℝ) (p : Point 2) {t : ℝ} (ht : 0 < t) :
    (∫ x, F x) = ∫ u, t^3 * F (p + t • u) := by
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun x => F (p+x)) t,
    hdim, smul_eq_mul, abs_of_pos (by positivity), mul_inv_cancel_left₀ (by positivity),
    integral_add_left_eq_self F p]

theorem affine_integral (G : ScalarStressKernel 2 (Fin 2))
    (l : Fin n → Fin 2) (y : Config 2 n) (i : Fin n) (a b : Fin 3) (k : ℕ) :
    affine G l i a b k y = -(∫ u, affineDensity G l y i a b k u) := by
  rw [affine, mode, integral_scale_shift _ (y i) (width_pos k)]
  simp only [affineDensity_eq]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
