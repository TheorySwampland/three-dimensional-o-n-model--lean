module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density

/-! Exterior magnetic probes for the reflected cube. Repeated window
labels are allowed. The uniform bound follows the observation through
every measurable coupling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior

open Critical MeasureTheory QFTInfra.Foundation
open scoped BoundedContinuousFunction

variable {U : Set (Point 2)} {Y : Field 2 → ℝ}

theorem of_finite {I : Type} [Fintype I] (f : I → Magnetic.Window U)
    (P : (I → ℝ) → ℝ) (hP : Continuous P) {M : ℝ} (hM : ∀ y, ‖P y‖ ≤ M) :
    Cylinder U (fun ω => P (fun i => ω (f i).val)) := by
  classical
  let s := Finset.univ.image f
  let F (i : I) : ↥s := ⟨f i,Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  let R (z : ↥s → ℝ) := P (fun i => z (F i))
  have hr : Continuous R := hP.comp (continuous_pi fun i => continuous_apply (F i))
  exact ⟨s,BoundedContinuousFunction.ofNormedAddCommGroup R hr M (fun _ => hM _),rfl⟩

theorem Cylinder.memLp_comp (h : Cylinder U Y) {Ξ : Type*} [MeasurableSpace Ξ]
    (ρ : Measure Ξ) [IsFiniteMeasure ρ] {F : Ξ → Field 2} (hF : Measurable F) :
    MemLp (fun ξ => Y (F ξ)) 2 ρ := by
  obtain ⟨C,_,hC⟩ := h.bounded
  exact MemLp.of_bound (h.continuous.measurable.comp hF).aestronglyMeasurable C
    (.of_forall fun _ => hC _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior
