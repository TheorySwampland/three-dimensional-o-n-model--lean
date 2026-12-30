module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream.Row

/-! The divergence constraint forces the remaining longitudinal component to vanish. -/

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

/-- Integrate the one remaining derivative. Both ends are fixed by compact support. -/
theorem longitudinal (hv : Solenoidal v) (hw : Solenoidal w)
    (he : ∀ j, j ≠ i → ∀ x, w j x = deriv Real.smoothTransition (x i) * total i R (v j) x) :
    w i = 0 := by
  funext x
  let C := ∑ j ∈ Finset.univ.erase i, fderiv ℝ (total i R (v j)) x (Rotation.axis j)
  let F (s : ℝ) := w i (line i x s) + Real.smoothTransition s * C
  have hd (s : ℝ) : HasDerivAt F 0 s := by
    have hs := (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) s
    have h₁ := (along (hw.smooth i) i x s).add (hs.hasDerivAt.mul_const C)
    have h₂ := hw.divergence (line i x s)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),add_comm] at h₂
    have h₃ : ∑ j ∈ Finset.univ.erase i, fderiv ℝ (w j) (line i x s) (Rotation.axis j) =
        deriv Real.smoothTransition s * C := by
      unfold C
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => transverse_deriv hv hw (Finset.mem_erase.mp hj).1
        (he j (Finset.mem_erase.mp hj).1) x s
    rw [h₃] at h₂
    rw [h₂] at h₁
    exact h₁
  have hc : ∀ a b, F a = F b :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
  obtain ⟨D,hD,hb⟩ := box_size hw
  have hneg : F (-D) = 0 := by
    have hD' : 0 ≤ D := zero_le_one.trans hD
    have hu : D ≤ ‖line i x (-D)‖ := by
      simpa only [abs_neg,abs_of_nonneg hD'] using line_abs_le i x (-D)
    unfold F
    rw [hb i _ hu,Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr hD'),zero_mul,add_zero]
  have hpos : F D = C := by
    have hu := (le_abs_self D).trans (line_abs_le i x D)
    unfold F
    rw [hb i _ hu,Real.smoothTransition.one_of_one_le hD,one_mul,zero_add]
  have hC : C = 0 := hpos.symm.trans ((hc _ _).trans hneg)
  have := (hc (x i) _).trans hneg
  simpa only [F,line_at,hC,mul_zero,add_zero,Pi.zero_apply] using this

/-- Removing one coordinate preserves all previously vanishing components. -/
theorem eliminate (hv : Solenoidal v) (i : Fin 3) :
    ∃ (P : Potential) (w : Velocity), Compact P ∧ Solenoidal w ∧
      v = currentOf P + w ∧ w i = 0 ∧ ∀ j, v j = 0 → w j = 0 := by
  obtain ⟨R,P,hP,he⟩ := transverse hv i
  let w := v - currentOf P
  have hw := solenoidal_sub hv (current_solenoidal hP)
  have hz : w i = 0 := longitudinal hv hw he
  refine ⟨P,w,hP,hw,?_,hz,fun j hj => ?_⟩
  · unfold w
    abel
  by_cases hji : j = i
  · rwa [hji]
  funext x
  change (v - currentOf P) j x = 0
  rw [he j hji,hj]
  simp [total,slice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream
end
