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

/-- The scalar function need only take values in the unit interval on
windows actually realized by fields. Repeated labels need no extension
of that condition away from their diagonal. -/
theorem of_unit {I : Type} [Fintype I] (f : I → SpinTest 2)
    (hc : ∀ i, HasCompactSupport ⇑(f i)) (hs : ∀ i, tsupport ⇑(f i) ⊆ U)
    (P : (I → ℝ) → ℝ) (hP : Continuous P) (h : ∀ ω : Field 2,
      P (fun i => ω (f i)) ∈ Set.Icc (0:ℝ) 1) :
    Cylinder U (fun ω => P (fun i => ω (f i))) := by
  let F (i : I) : Magnetic.Window U := ⟨f i,hc i,hs i⟩
  let Q (y : I → ℝ) := max (0:ℝ) (min (P y) 1)
  have hQ : Continuous Q := continuous_const.max (hP.min continuous_const)
  have hb (y) : ‖Q y‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ Q y from le_max_left ..)]
    exact max_le zero_le_one (min_le_right ..)
  have he : (fun ω : Field 2 => P (fun i => ω (f i))) =
      (fun ω : Field 2 => Q (fun i => ω (F i).val)) := by
    funext ω
    change _ = max (0:ℝ) (min (P (fun i => ω (f i))) 1)
    rw [min_eq_left (h ω).2, max_eq_right (h ω).1]
  rw [he]
  exact of_finite F Q hQ hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior
