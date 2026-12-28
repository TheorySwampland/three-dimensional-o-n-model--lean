module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Height

/-! # Collect the dimension factor into one mesh power after refreshing the height -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local

open Response.Annulus (Budget)
open Filter

def amplitude (a B : ℝ) (m : ℕ) (K R D h : ℝ) :=
  constant a B m * K * R ^ 6 * D ^ 8 * h⁻¹ ^ (3 + 4*m)

theorem amplitude_nonneg (a B : ℝ) (m : ℕ) (R D : ℝ) {K h : ℝ}
    (hk : 0 ≤ K) (hh : 0 < h) : 0 ≤ amplitude a B m K R D h := by
  have hc := constant_pos a B m
  unfold amplitude
  positivity

theorem mesh_price (P : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ M : ℝ in atTop, ∀ {a B K R U h : ℝ} {m L : ℕ} {F : Height.Label → ℝ},
      0 ≤ K → 0 < h → 1 ≤ U * h⁻¹ ^ 3 → M ≤ L →
      Budget F ((U * h⁻¹ ^ 3) * (6 * (P * M ^ (3 : ℝ) * Real.exp (-(β * M))))) →
      Budget (fun η => amplitude a B m K R (U * h⁻¹ ^ 3) h *
        (Real.sqrt (Real.sqrt (F η)) + Real.exp (-((L:ℝ)^2) / 4)))
        (2 * constant a B m * K * R ^ 6 * U ^ 9 * h⁻¹ ^ (30 + 4*m) *
          Real.exp (-(decay β * M))) := by
  filter_upwards [height_exponential P hβ] with M he a B K R U h m L F hk hh hu hL hf
  refine (he hu (amplitude_nonneg a B m R (U * h⁻¹ ^ 3) hk hh) hL hf).mono ?_
  unfold amplitude
  rw [pow_add _ 30, pow_add _ 3 (4*m)]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
