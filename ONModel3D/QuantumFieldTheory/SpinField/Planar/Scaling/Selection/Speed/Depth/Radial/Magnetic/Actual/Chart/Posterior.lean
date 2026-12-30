module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Adjoint

/-! In detector coordinates the posterior is multiplication by the
incoming mass. On the normalized signed orbit its mixed terms vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart

open Filter Finset Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent
open FormalMultilinearSeries
open Layer.Word (profile)
open scoped Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {r : Row B X} {D D' : Detector A X} {u : E →L[ℝ] ℝ}
    {P : ℤ → FormalMultilinearSeries ℝ X (X × (E →L[ℝ] ℝ))}

private theorem mixed {k : ℕ} (r : Row B X) (u : E →L[ℝ] ℝ)
    (w : Fin k → Layers X (E →L[ℝ] ℝ)) (h : ∀ i, (w i).2.2 B.one = 0) :
    Kernel.mixed (r.posterior u) k w = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    let e : Fin k ⊕ Fin 1 ≃ Fin (k+1) := finSumFinEquiv.trans (finCongr rfl)
    change r.posterior u k (fun j => (w (e (.inl j))).1.1) (w (e (.inr 0))).2.2 = 0
    rw [Row.posterior_apply,h,zero_smul]

variable (h : Kernel.Normalized (r.forward D') (r.posterior u) u B.mass (B.cylinders.operator D) P)

include h in
theorem mixed_zero (i : ℤ) :
    (Kernel.mixed (r.posterior u)).comp (Orbit.pair P i) = 0 := by
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  rw [FormalMultilinearSeries.comp,_root_.sum_apply]
  exact sum_eq_zero fun c _ => by
    rw [compAlongComposition_apply]
    exact mixed r u _ (fun _ => h.tangent (i+1) _ _)

include h in
theorem posterior (hu : u B.one = 1) (i : ℤ) :
    Kernel.functional P i = r.terms.comp (Kernel.variation P i) := by
  have he := Kernel.resolve h.solves (by rw [Row.baseline_apply,hu,one_smul]) h.centered i
  rw [Kernel.product,Kernel.sum_comp,mixed_zero h,add_zero] at he
  have h₁ : (r.law u).comp (Kernel.variation P i) =
      constFormalMultilinearSeries ℝ X u + Kernel.functional P i := by
    rw [Kernel.functional,← he]
    symm
    funext k
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [FormalMultilinearSeries.comp,_root_.sum_apply,compAlongComposition_apply]
    refine sum_congr rfl fun c _ => ?_
    change r.posterior u c.length (potential X (E →L[ℝ] ℝ) ∘
      (Orbit.pair P i).applyComposition c v) u = _
    rw [Row.posterior_apply,hu,one_smul]
    rfl
  rw [Row.law,Kernel.sum_comp,Kernel.const_comp] at h₁
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  have hb := DFunLike.congr_fun (congrFun h₁ k) v
  simp only [FormalMultilinearSeries.add_apply,_root_.add_apply] at hb
  exact (add_left_cancel hb).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart
end
