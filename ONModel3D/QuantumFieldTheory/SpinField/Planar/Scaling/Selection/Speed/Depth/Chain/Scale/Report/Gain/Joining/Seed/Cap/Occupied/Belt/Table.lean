module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Triple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Admission

/-! The middle graph is fixed during selection. Its state may be paired with every transformed exterior word, including representatives used to extend the two exterior quotients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph lift)
open Spherical.Mixed.Magnetic (allowed)
open Spherical.Mixed.Magnetic.Raw (chart_extension globalAt)
open Spherical.Mixed.Terminal (Same)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch
open Spherical.Projection.Registration.Patch.Cut (Packed OpenAt)
open Lens (pole pole_norm)
open Folded (face Visible visible_raw face_state_raw)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F} {J : Graph}
    {o : F.Tables} {l : Grade.Gain F o} {b : Book κ} {η : Wide} {C A Δ : ℝ}
    {z : Atlas.Space} (p : Grade.Raw l b η C A Δ) (q : Sphere)

local notation "σ" => b.state p.L p.D F

set_option maxHeartbeats 1500000 in
theorem table (hz : Equatorial z) (hf : Fit F) (hj : Packed M J) (hc : OpenAt M z J) :
    ∃ O : Space ℝ →ₗ[ℝ] Space ℝ →ₗ[ℝ] ℝ,
      (∀ x y, Same p.L x y → ∀ a, O x a = O y a) ∧
      (∀ x y, Same p.L x y → ∀ a, O a x = O a y) ∧
      (∀ x y, affine ℝ q x ∈ allowed ℝ (pole true) z →
        affine ℝ q y ∈ allowed ℝ (pole false) z →
          O x y = triple p J z (affine ℝ q x) (affine ℝ q y)) ∧
      ∀ x y, Visible M (pole_norm true) z q x → Visible M (pole_norm false) z q y →
        Separated M (face (pole_norm true) q x) (face (pole_norm false) q y) →
        Separated M J (face (pole_norm true) q x) → Separated M J (face (pole_norm false) q y) →
        O ((σ) x) ((σ) y) = globalAt p M
          (union J (union (face (pole_norm true) q x) (face (pole_norm false) q y))) := by
  obtain ⟨T,hT,h₁⟩ := chart_extension p q (pole_norm true) hz.norm
  obtain ⟨U,hU,h₂⟩ := chart_extension p q (pole_norm false) hz.norm
  let L := p.L.comp (LinearMap.mul ℝ _ (J.state z b p.L p.D F))
  let O := LinearMap.mk₂ ℝ (fun x y => L (T x * U y))
    (fun x y a => by rw [map_add,add_mul,map_add])
    (fun c x y => by rw [map_smul,smul_mul_assoc,map_smul])
    (fun x y a => by rw [map_add,mul_add,map_add])
    (fun c x y => by rw [map_smul,mul_smul_comm,map_smul])
  have he (x y : Space ℝ) (hx : affine ℝ q x ∈ allowed ℝ (pole true) z)
      (hy : affine ℝ q y ∈ allowed ℝ (pole false) z) :
      O x y = triple p J z (affine ℝ q x) (affine ℝ q y) :=
    ((hT x hx).mul (hU y hy)) (J.state z b p.L p.D F)
  refine ⟨O,fun x y h a => congrArg (fun t => L (t * U a)) (h₁ _ _ h),
    fun x y h a => congrArg (fun t => L (T a * t)) (h₂ _ _ h),he,?_⟩
  intro x y hx hy ha hs ht
  rw [he _ _ (visible_raw p (pole_norm true) hz.norm q hf hx)
    (visible_raw p (pole_norm false) hz.norm q hf hy),
    ← face_state_raw _ q x p hf hx.legal,← face_state_raw _ q y p hf hy.legal]
  exact evaluate p hf hz.norm hj hx.full.toPacked hy.full.toPacked ha hs ht hc hx.clear hy.clear
    (Projection.MarkStep.Top.own hx.full.internal (fun _ => rfl))
    (Projection.MarkStep.Top.own hy.full.internal (fun _ => rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
