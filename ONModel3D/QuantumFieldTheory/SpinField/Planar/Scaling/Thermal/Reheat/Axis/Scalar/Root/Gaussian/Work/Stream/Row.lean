module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream.Support

/-! Eliminate the longitudinal derivative in each transverse component of the velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream

open Critical Filter MeasureTheory QFTInfra.Foundation
open Motion (Velocity Solenoidal)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity velocity_apply)
open Selection.Network.Eliminate.Origin.Cap.Traction (current_solenoidal)
open scoped Topology ContDiff

variable {i j : Fin 3} {R s t : ℝ} {x : Point 2} {f : Point 2 → ℝ}

variable {v w : Velocity}

theorem solenoidal_sub (hv : Solenoidal v) (hw : Solenoidal w) : Solenoidal (v-w) := by
  refine ⟨fun j => (hv.smooth j).sub (hw.smooth j),
    fun j => (hv.compact j).sub (hw.compact j),fun x => ?_⟩
  have he (j : Fin 3) : fderiv ℝ ((v-w) j) x (Rotation.axis j) =
      fderiv ℝ (v j) x (Rotation.axis j) - fderiv ℝ (w j) x (Rotation.axis j) := by
    rw [Pi.sub_apply,fderiv_sub ((hv.smooth j).differentiable (by simp) x)
      ((hw.smooth j).differentiable (by simp) x)]
    rfl
  simp only [he,Finset.sum_sub_distrib,hv.divergence x,hw.divergence x,sub_zero]

abbrev currentOf := Selection.Network.Eliminate.Origin.Cap.Traction.current

def Compact (P : Potential) : Prop := ∀ i j, HasCompactSupport ⇑(P i j)

theorem transverse (hv : Solenoidal v) (i : Fin 3) :
    ∃ (R : ℝ) (P : Potential), Compact P ∧ ∀ j, j ≠ i → ∀ x,
      (v - currentOf P) j x = deriv Real.smoothTransition (x i) * total i R (v j) x := by
  obtain ⟨R,hR,hb⟩ := box_size hv
  have hc (j) := primitive_compact (hv.smooth j).continuous hR (hb j) i
  let g (j : Fin 3) : RealTest := (hc j).toSchwartzMap (primitive_smooth (hv.smooth j) i R)
  let P : Potential := fun j k => if k = i then g j else 0
  refine ⟨R,P,?_,fun j hj x => ?_⟩
  · intro j k
    by_cases he : k = i
    · rw [show P j k = g j from ite_eq_left he]
      exact hc j
    rw [show P j k = 0 from ite_eq_right he]
    exact HasCompactSupport.zero
  change v j x - velocity P j x = _
  rw [velocity_apply,Finset.sum_eq_single i]
  · have h₀ : fderiv ℝ (P i j) x = 0 := by
      rw [show P i j = 0 from ite_eq_right hj]
      exact fderiv_const_apply (𝕜 := ℝ) (0:ℝ)
    rw [h₀,_root_.zero_apply,sub_zero,show P j i = g j from ite_eq_left rfl]
    change v j x - fderiv ℝ (primitive i R (v j)) x (Rotation.axis i) = _
    rw [primitive_deriv (hv.smooth j),sub_sub_cancel]
  · intro k _ hk
    rw [show P j k = 0 from ite_eq_right hk,show P k j = 0 from ite_eq_right hj,sub_self]
  simp

theorem transverse_deriv (hv : Solenoidal v) (hw : Solenoidal w)
    (hj : j ≠ i) (he : ∀ x, w j x = deriv Real.smoothTransition (x i) * total i R (v j) x)
    (x : Point 2) (s : ℝ) :
    fderiv ℝ (w j) (line i x s) (Rotation.axis j) =
      deriv Real.smoothTransition s * fderiv ℝ (total i R (v j)) x (Rotation.axis j) := by
  rw [← slope (hw.smooth j),line_other hj]
  have h₁ : (fun t => w j (line j (line i x s) t)) =
      fun t => deriv Real.smoothTransition s * total i R (v j) (line j x t) := by
    funext t
    rw [he,line_commute hj.symm,line_self,total_line]
  rw [h₁]
  have hd := (along (total_smooth (hv.smooth j) i R) j x (x j)).const_mul
    (deriv Real.smoothTransition s)
  simpa only [line_at] using hd.deriv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream
end
