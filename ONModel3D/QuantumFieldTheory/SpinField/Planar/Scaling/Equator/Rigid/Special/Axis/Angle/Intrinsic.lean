module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Tangent

/-! The modular motion of the intrinsic graph is evaluated against its
own continuous diagonal coefficient. A first derivative suffices since
the finite logarithmic moment has already descended from the net. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open MeasureTheory Filter Critical Margin
open Critical.Rotation (EnergyPoint)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Projection.Inversion (region TwoPoint ordered)
open Projection (Inside)
open Transfer (diamond)
open scoped Topology InnerProductSpace

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q B C Δ a b : ℝ} {F : RealTest}

theorem leg_integrable (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal B • Spectral.weight q) (hf : HasCompactSupport ⇑F) :
    Integrable (fun z => spectralLeg σ F z) σ :=
  (read_integrable hm hq hcap hf).congr (spectralLeg_apply (read_memLp hm hq hcap hf)).symm

variable [SigmaFinite σ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)}

theorem intrinsic (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal B • Spectral.weight q)
    (ht : TwoPoint J Δ C) (hΔ : 0 ≤ Δ)
    (hleg : ∀ f g : RealTest, HasCompactSupport ⇑f → HasCompactSupport ⇑g →
      Integrable (ordered Δ C f g) ∧
      ⟪spectralLeg σ f, spectralLeg σ g⟫_ℂ = ∫ u, ordered Δ C f g u)
    (hclose : closure (Projection.windows (spectralLeg σ) (diamond a b)) =
      (realWindows σ (diamond a b) : Set (Lp ℂ 2 σ)))
    (hab : 0 < a+b) (hf : Inside (diamond a b) F)
    (he : Endpoint (realWindows σ (diamond a b)) (spectralLeg σ F)) :
    form (realWindows σ (diamond a b)) (spectralLeg σ F) =
      first (diagonalKernel (spectralLeg σ F)) (generator Δ a b F) := by
  obtain ⟨A,hA⟩ := he.standard
  obtain ⟨f,hf',rfl⟩ := affineTest_exists Δ hab hf
  let x := spectralLeg σ (affineTest Δ hab f)
  let u := fun s => affineTest Δ hab (Projection.Shift.action Δ hf' s)
  have hx : Integrable (fun z => x z) σ := leg_integrable hm hq hcap hf.1
  have hi (s : ℝ) : HasCompactSupport ⇑(u s) :=
    ((affineTest_inside Δ hab _).mpr (Projection.Shift.action_inside Δ hf' s)).1
  have hdiag (s : ℝ) :
      ⟪x,evolution (realWindows σ (diamond a b)) s x⟫_ℂ =
        ∫ y, (u s y : ℂ) * diagonalKernel x y := by
    rw [← hA,evolution_standard]
    exact (congrArg (fun z => ⟪x,z⟫_ℂ) (affine_motion hA hclose hab ht hleg hΔ hf' s)).trans
      (diagonalKernel_read hx (hi s) (read_memLp hm hq hcap (hi s)))
  obtain ⟨hu,⟨K,hK,hs⟩,hd⟩ := Transfer.affine_tangent Δ hab hf'
  have h₁ := (differentiate (u := fun s => ⇑(u s)) hu hK hs hd (continuous_diagonalKernel hx)).2
  have h₂ := he.derivative
  rw [← funext hdiag] at h₁
  have h₃ := congrArg Complex.im (h₂.unique h₁)
  rw [Complex.I_mul_im,Complex.ofReal_re] at h₃
  exact h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
