module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Price
import Mathlib.Tactic.Positivity

/-! Read each retained shell directly from the measured table. The geometric estimate is independent of the signed observation time and of the choice of diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {c : Option (Fin F.ends.count)} {j : ℕ} {y : Point 2} {δ : ℝ}
open Time (Fits Enclosed Margin extent height)

open Flow.Room (Ample)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048

variable (a : Ample F N F.bound) (hf : Flow.Fit F) (hd : Margin F δ) (α : Wide)
    (c : Option (Fin F.ends.count)) (j : ℕ)

def read : Table.Map Hulled →L[ℝ] Table.Map (Unit × Point 2) :=
  Flow.pullback (fun p => hull F N c j p.2) ((measurable_hull ..).comp measurable_snd)
    (fun p => (region F N c j).indicator (tax F N α δ c j) p.2)
    (((measurable_tax ..).indicator (measurable_region ..)).comp measurable_snd)
    (mul_nonneg (price_nonneg ..) (by positivity)) (fun p => tax_bound a hf hd α c j p.2)

theorem read_bound : ‖read a hf hd α c j‖ ≤ price F N δ * (3/4)^j :=
  Flow.pullback_norm ..

def integral : Table.Map Hulled →L[ℝ] ℝ :=
  (Table.eval ()).comp ((Flow.fiber volume (kernel F N c j) (measurable_kernel ..)
    F.bound_nonneg (kernel_integrable F N c j) (kernel_mass F N c j)).comp
      (read a hf hd α c j))

theorem integral_apply (T : Table.Map Hulled) :
    integral a hf hd α c j T =
      ∫ y, kernel F N c j ((),y) * (tax F N α δ c j y * T (hull F N c j y)) := by
  change (∫ y, kernel F N c j ((),y) *
    ((region F N c j).indicator (tax F N α δ c j) y * T (hull F N c j y))) = _
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ region F N c j
  · rw [Set.indicator_of_mem hy]
  rw [kernel_zero hy,zero_mul,zero_mul]

theorem integral_bound :
    ‖integral a hf hd α c j‖ ≤ (F.bound * price F N δ) * (3/4)^j := by
  have hn := F.bound_nonneg
  have hv := price_nonneg F N δ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
  refine (Flow.fiber_bound (μ := volume) (kernel_integrable F N c j)
    (kernel_mass F N c j) (read a hf hd α c j T) ()).trans ?_
  rw [mul_assoc F.bound,mul_assoc F.bound]
  exact mul_le_mul_of_nonneg_left (((read a hf hd α c j).le_opNorm T).trans
    (mul_le_mul_of_nonneg_right (read_bound a hf hd α c j) (norm_nonneg T))) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
