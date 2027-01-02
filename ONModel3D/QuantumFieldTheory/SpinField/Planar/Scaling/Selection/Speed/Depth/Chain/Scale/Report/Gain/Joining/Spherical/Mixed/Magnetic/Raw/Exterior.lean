module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Null
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Section

/-! Extend the joint reading through the two raw exterior equivalence relations. A single table works for all legal pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw

open Network Network.Flow Network.Flow.Mark
open Mixed.Terminal (Same)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ}
    {o : F.Tables} {l : Grade.Gain F o} {b : Book κ} {η : Wide} {C A Δ : ℝ}
    {z v w : Atlas.Space} (p : Grade.Raw l b η C A Δ)

theorem chart_extension (q : Sphere) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ∃ T : Module.End ℝ (Space ℝ),
      (∀ x, affine ℝ q x ∈ allowed ℝ z w →
        Same p.L (T x) (lift ℝ z w (affine ℝ q x))) ∧
      ∀ x y, Same p.L x y → T x = T y := by
  obtain ⟨S,hS,h₁,h₂⟩ := representative p.L (allowed ℝ z w)
  refine ⟨(lift ℝ z w).toLinearMap.comp (S.comp (affine ℝ q).toLinearMap),?_,?_⟩
  · intro x hx
    exact same_lift p.exchangeable p.continuous p.conformal hz hw (hS _) hx (h₁ _ hx)
  intro x y he
  exact congrArg (lift ℝ z w) (h₂ _ _ (same_affine (Grade.Raw.law_similar p.exchangeable p.conformal) he q))

theorem exterior (q r : Sphere) (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ O : Space ℝ →ₗ[ℝ] Space ℝ →ₗ[ℝ] ℝ,
      (∀ x y, Same p.L x y → ∀ a, O x a = O y a) ∧
      (∀ x y, Same p.L x y → ∀ a, O a x = O a y) ∧
      ∀ x y, affine ℝ q x ∈ allowed ℝ z w → affine ℝ r y ∈ allowed ℝ v w →
        O x y = joint p z v w (affine ℝ q x) (affine ℝ r y) := by
  obtain ⟨T,hT,h₁⟩ := chart_extension p q hz hw
  obtain ⟨U,hU,h₂⟩ := chart_extension p r hv hw
  let O := LinearMap.mk₂ ℝ (fun x y => p.L (T x * U y))
    (fun x y a => by rw [map_add,add_mul,map_add])
    (fun c x y => by rw [map_smul,smul_mul_assoc,map_smul])
    (fun x y a => by rw [map_add,mul_add,map_add])
    (fun c x y => by rw [map_smul,mul_smul_comm,map_smul])
  refine ⟨O,?_,?_,?_⟩
  · intro x y h a
    exact congrArg (fun t => p.L (t * U a)) (h₁ _ _ h)
  · intro x y h a
    exact congrArg (fun t => p.L (T a * t)) (h₂ _ _ h)
  intro x y hx hy
  exact ((hT x hx).mul (hU y hy)).finish

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw
end
