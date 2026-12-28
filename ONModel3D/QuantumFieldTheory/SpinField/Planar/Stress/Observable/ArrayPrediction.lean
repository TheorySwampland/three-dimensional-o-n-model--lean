module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ShiftSum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Mirror

/-!
# Prediction under the internal and spatial projections

The Gibbs update commutes with internal averaging, and its value is
supported inside the free cube. For the degenerate radius zero the
spatial projection itself vanishes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

private theorem zero_of_admissible {p : Part} {X : Observable} (h : Admissible p X)
    (hs : DependsOn X (box 0 : Set Site)) : X = 0 := by
  funext σ
  have he (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
      X (σ ∘ signedPermutation π (direction ∘ s)) = X σ := by
    apply hs
    intro u hu
    have h0 : u = 0 := by
      funext i
      have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i)
      change u i = 0
      omega
    subst u
    apply congrArg σ
    funext i
    simp [signedPermutation]
  change X σ = 0
  cases p with
  | diagonal =>
    have hn := h.swap_diagonal σ (fun _ => true)
    rw [he] at hn
    exact neg_eq_self.mp hn.symm
  | shear =>
    have hn := h.sign_character σ ![false, true, true]
    rw [he] at hn
    exact neg_eq_self.mp (by simpa [direction] using hn.symm)

theorem prediction_internalAverage_le {F : Observable} {r : ℕ} (hr : 0 < r)
    (hF : IsBoundedObservable F) (hs : DependsOn F (box r : Set Site)) :
    prediction (internalAverage F) r ≤ prediction F r := by
  rw [prediction_eq_gibbsAverage hF.internalAverage.1, prediction_eq_gibbsAverage hF.1,
    ← internalAverage_gibbsAverage hF]
  exact integral_internalAverage_abs_le (hF.gibbsAverage _)
    ((gibbsAverage_wall hr hF.1 hs).mono (Finset.coe_subset.mpr Finset.sdiff_subset))

theorem prediction_project_le (p : Part) {F : Observable} {r : ℕ}
    (hF : IsBoundedObservable F) (hs : DependsOn F (box r : Set Site)) :
    prediction (project p (internalAverage F)) r ≤ projectCost p * prediction F r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hc : IsCylinderProbe F := ⟨hF, 0, hs⟩
    rw [zero_of_admissible (hc.internalAverage.project p)
      (project_dependsOn p (internalAverage_dependsOn hs))]
    have hz : prediction 0 0 = 0 := by simp [prediction, finiteExpectation]
    rw [hz]
    exact mul_nonneg (projectCost_pos p).le (prediction_nonneg _ _)
  · rw [← projectAlong_polarization, projectCost_eq]
    exact (prediction_projectAlong_le hF.internalAverage p _ r).trans
      (mul_le_mul_of_nonneg_left (prediction_internalAverage_le hr hF hs) (projectionCost_nonneg _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
