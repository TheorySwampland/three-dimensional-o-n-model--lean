module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Support

/-! Keep the original mass and pointwise cutoffs of the density symbol. Both are identically inactive on each nonempty diagram in the physical region. -/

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

open Network.Flow (Weight)
open Flow.Room (Ample)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048

def grain (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count)) (j : ℕ)
    (p : Unit × Point 2) :=
  (region F N c j).indicator (fun y => ((hull F N c j y).2.2.val^3)⁻¹) p.2

def kernel (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count)) (j : ℕ) :=
  Flow.fairKernel volume (grain F N c j) (fun _ => 1) F.bound

def keep (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count)) (j : ℕ) :=
  Weight.trim (F.diagram.pull (fun y => Flow.pad (hull F N c j y).1 (hull F N c j y).2)
      (Flow.measurable_pad.comp (measurable_hull F N c j)))
    (F.diagram.pull (fun _ : Point 2 => Flow.pad (scene F c Frame.unit j) Frame.unit)
      measurable_const) (fun _ => 1) F.bound

theorem measurable_grain (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count)) (j : ℕ) :
    Measurable (grain F N c j) :=
  ((((measurable_subtypeVal.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_hull F N c j)))).pow_const 3).inv).indicator
      (measurable_region F N c j)).comp measurable_snd

theorem measurable_kernel (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count)) (j : ℕ) :
    Measurable (kernel F N c j) :=
  Flow.measurable_fairKernel (measurable_grain ..) measurable_const

theorem measurable_keep (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count)) (j : ℕ) :
    Measurable (keep F N c j) :=
  Weight.measurable_trim _ _ measurable_const _

theorem kernel_integrable (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count))
    (j : ℕ) (p : Unit) : Integrable (fun y => kernel F N c j (p,y)) volume :=
  Flow.fairKernel_integrable (measurable_grain ..) p

theorem kernel_mass (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count))
    (j : ℕ) (p : Unit) : ∫ y, |kernel F N c j (p,y)| ≤ F.bound :=
  Flow.fairKernel_bound (measurable_grain ..) F.bound_nonneg (fun _ => one_pos) p

theorem kernel_zero (hy : y ∉ region F N c j) : kernel F N c j ((),y) = 0 := by
  rw [kernel,Flow.fairKernel]
  split
  · rw [grain,Set.indicator_of_notMem hy,zero_div]
  rfl

variable (a : Ample F N F.bound) (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3))

include a hf hp

theorem kernel_eq (hn : (scene F c Frame.unit j).1 ≠ 0) (hy : y ∈ region F N c j) :
    kernel F N c j ((),y) = ((hull F N c j y).2.2.val^3)⁻¹ := by
  have h : Flow.Fair volume (grain F N c j) (fun _ => 1) F.bound () :=
    (prepared a hf hp c j).mass hn
  rw [kernel,Flow.fairKernel,ite_eq_left h,div_one,grain,Set.indicator_of_mem hy]

theorem keep_eq (hn : (scene F c Frame.unit j).1 ≠ 0) (hy : y ∈ region F N c j) :
    keep F N c j y = 1 := by
  unfold keep
  apply Weight.trim_eq
  exact (prepared a hf hp c j).price hn y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
