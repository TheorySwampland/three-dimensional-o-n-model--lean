module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier
public import UniqueCFT.Geometry.Wedge.Conjugate
public import Mathlib.MeasureTheory.Group.Circle

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory UniqueCFT.Geometry.Wedge
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def phaseMap (f : X → Circle) (hf : Measurable f) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  multiplier μ (fun ω => (f ω : ℂ)) (Circle.measurable_coe.comp hf) ⟨1, fun _ => by simp⟩

private theorem phaseMap_ae (f : X → Circle) (hf : Measurable f) (x : Lp ℂ 2 μ) :
    ⇑(phaseMap f hf x) =ᵐ[μ] fun ω => (f ω : ℂ) * x ω :=
  multiplier_ae μ _ _ _ x

private theorem phaseMap_inverse (f g : X → Circle) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ ω, f ω * g ω = 1) (x : Lp ℂ 2 μ) :
    phaseMap f hf (phaseMap g hg x) = x := by
  apply Lp.ext
  filter_upwards [phaseMap_ae f hf (phaseMap g hg x), phaseMap_ae g hg x] with ω h₁ h₂
  have hfg := congrArg ((↑) : Circle → ℂ) (h ω)
  simp only [Circle.coe_mul, Circle.coe_one] at hfg
  rw [h₁, h₂, ← mul_assoc, hfg, one_mul]

private def phaseEquiv (f : X → Circle) (hf : Measurable f) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearEquiv :=
    { (phaseMap (μ := μ) f hf).toLinearMap with
      invFun := phaseMap (fun ω => (f ω)⁻¹) hf.inv
      left_inv := phaseMap_inverse _ f hf.inv hf fun ω => inv_mul_cancel (f ω)
      right_inv := phaseMap_inverse f _ hf hf.inv fun ω => mul_inv_cancel (f ω) }
  norm_map' := fun x => by
    change ‖phaseMap f hf x‖ = ‖x‖
    have hnorm : (fun ω => ‖phaseMap f hf x ω‖) =ᵐ[μ] fun ω => ‖x ω‖ := by
      filter_upwards [phaseMap_ae f hf x] with ω hω
      simp [hω]
    rw [Lp.norm_def, Lp.norm_def,
      ← eLpNorm_norm _ (Lp.aestronglyMeasurable (phaseMap f hf x)),
      ← eLpNorm_norm _ (Lp.aestronglyMeasurable x), eLpNorm_congr_ae hnorm]

/-- Transport multiplication by a measurable phase to the Hilbert space. -/
def rotate (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] H) (f : X → Circle) (hf : Measurable f) : Motion H :=
  (U.symm.trans (phaseEquiv f hf)).trans U

variable (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] H)

theorem rotate_map (f : X → Circle) (hf : Measurable f) :
    (rotate U f hf).toLinearIsometry.toContinuousLinearMap =
      U.toLinearIsometry.toContinuousLinearMap.comp
        ((multiplier μ (fun ω => (f ω : ℂ)) (Circle.measurable_coe.comp hf)
          ⟨1, fun _ => by simp⟩).comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
  ext1 x
  rfl

theorem rotate_conj [CompleteSpace H] (f : X → Circle) (hf : Measurable f) :
    (rotate U f hf).toLinearIsometry.toContinuousLinearMap =
      U.conjStarAlgEquiv (multiplier μ (fun ω => (f ω : ℂ)) (Circle.measurable_coe.comp hf)
        ⟨1, fun _ => by simp⟩) := by
  ext1 x
  rfl

theorem rotate_ae (f : X → Circle) (hf : Measurable f) (x : H) :
    ⇑(U.symm (rotate U f hf x)) =ᵐ[μ] fun ω => (f ω : ℂ) * U.symm x ω := by
  change ⇑(U.symm (U (phaseMap f hf (U.symm x)))) =ᵐ[μ] _
  rw [U.symm_apply_apply]
  exact phaseMap_ae f hf (U.symm x)

theorem rotate_mul (f g : X → Circle) (hf : Measurable f) (hg : Measurable g) :
    rotate U (fun ω => f ω * g ω) (hf.mul hg) = rotate U f hf * rotate U g hg := by
  apply LinearIsometryEquiv.ext
  intro x
  apply U.symm.injective
  apply Lp.ext
  change ⇑(U.symm (rotate U (fun ω => f ω * g ω) (hf.mul hg) x)) =ᵐ[μ]
    ⇑(U.symm (rotate U f hf (rotate U g hg x)))
  filter_upwards [rotate_ae U (fun ω => f ω * g ω) (hf.mul hg) x,
    rotate_ae U f hf (rotate U g hg x),
    rotate_ae U g hg x] with ω hfg hfx hgx
  rw [hfg, hfx, hgx, Circle.coe_mul, mul_assoc]

@[simp] theorem rotate_one : rotate U (fun _ => (1 : Circle)) measurable_const = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  apply U.symm.injective
  apply Lp.ext
  change ⇑(U.symm (rotate U (fun _ => (1 : Circle)) measurable_const x)) =ᵐ[μ] ⇑(U.symm x)
  simpa only [Circle.coe_one, one_mul] using rotate_ae U (fun _ => (1 : Circle)) measurable_const x

theorem rotate_congr (f g : X → Circle) (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[μ] g) : rotate U f hf = rotate U g hg := by
  apply LinearIsometryEquiv.ext
  intro x
  apply U.symm.injective
  apply Lp.ext
  filter_upwards [rotate_ae U f hf x, rotate_ae U g hg x, he] with ω h₁ h₂ hω
  rw [h₁, h₂, hω]

theorem rotate_inv (f : X → Circle) (hf : Measurable f) :
    rotate U (fun ω => (f ω)⁻¹) hf.inv = (rotate U f hf)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rotate_mul U (fun ω => (f ω)⁻¹) f hf.inv hf]
  exact (rotate_congr U _ _ (hf.inv.mul hf) measurable_const
    (.of_forall fun ω => inv_mul_cancel (f ω))).trans (rotate_one U)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
