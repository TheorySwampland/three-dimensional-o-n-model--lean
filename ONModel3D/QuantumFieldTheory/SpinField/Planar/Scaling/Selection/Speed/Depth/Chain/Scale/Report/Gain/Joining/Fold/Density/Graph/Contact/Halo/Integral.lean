module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Kernel
import Mathlib.Tactic.Positivity

/-! The annular integral is a continuous linear functional on the common density table. The bound grows by at most three halves for each additional shell, before applying the outer half discount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Rooted Hulled)
open Time (Fits Enclosed Margin height rootHeight extent)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {z : Rooted}
    {j : ℕ} {y : Point 2} {δ : ℝ}

open Flow.Room (Ample ClearAt)

variable (a : Ample F N F.bound) (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3))
    (hc : ClearAt F z.1 z.2.1) (hd : Margin F δ) (α : Wide) (j : ℕ)

def read : Table.Map Hulled →L[ℝ] Table.Map (Unit × Point 2) :=
  Flow.pullback (fun p => hull F N z j p.2) ((measurable_hull ..).comp measurable_snd)
    (fun p => (region F N z j).indicator (tax F N α δ z j) p.2)
    (((measurable_tax ..).indicator (measurable_region ..)).comp measurable_snd)
    (mul_nonneg (price_nonneg ..) (by positivity)) (fun p => tax_bound a hf hp hc hd α j p.2)

theorem read_bound : ‖read a hf hp hc hd α j‖ ≤ price F N α δ z * (3/2)^j :=
  Flow.pullback_norm ..

def integral : Table.Map Hulled →L[ℝ] ℝ :=
  (Table.eval ()).comp ((Flow.fiber volume (kernel F N z j) (measurable_kernel ..)
    F.bound_nonneg (kernel_integrable a hf hp hc j) (kernel_mass a hf hp hc j)).comp
      (read a hf hp hc hd α j))

theorem integral_apply (T : Table.Map Hulled) :
    integral a hf hp hc hd α j T =
      ∫ y, kernel F N z j ((),y) * (tax F N α δ z j y * T (hull F N z j y)) := by
  change (∫ y, kernel F N z j ((),y) *
    ((region F N z j).indicator (tax F N α δ z j) y * T (hull F N z j y))) = _
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ region F N z j
  · rw [Set.indicator_of_mem hy]
  rw [kernel_zero hy,zero_mul,zero_mul]

theorem integral_bound :
    ‖integral a hf hp hc hd α j‖ ≤ F.bound * (price F N α δ z * (3/2)^j) := by
  have hn := F.bound_nonneg
  have hv := price_nonneg F N α δ z
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
  refine (Flow.fiber_bound (μ := volume) (kernel_integrable a hf hp hc j)
    (kernel_mass a hf hp hc j) (read a hf hp hc hd α j T) ()).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (((read a hf hp hc hd α j).le_opNorm T).trans
    (mul_le_mul_of_nonneg_right (read_bound a hf hp hc hd α j) (norm_nonneg T))) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
