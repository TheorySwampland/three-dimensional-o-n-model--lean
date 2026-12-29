module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Mirror

/-! On actual square-integrable magnetic readings the orthogonal action
is isometric. At a centered observation ball it commutes with placement
at every positive radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Equator.Rigid (normalizedLaw)
open Selection.Letter.Packet.Field.Radial
open Matrix
open Stress.Shear.Net
open Stress.Shear.Net.Window (raw)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_apply)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} (s : System Q Δ) (hw : Reconstructs (normalizedLaw Q) M W)
    {B : Tensor} (hB : B.transpose * B = 1)

def turn : Ambient Q →ₗᵢ[ℝ] Ambient Q :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (Law.motion_preserving 0 B hB s.regular hw)

theorem turn_raw (a : Block) :
    turn s hw hB (raw s.regular.products a) =
      raw s.regular.products (a.map (twist hB)) := by
  have hp := Law.motion_preserving 0 B hB s.regular hw
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (raw s.regular.products a) hp,
    hp.quasiMeasurePreserving.ae (Law.product_ae s.regular.products a.tests),
    Law.product_ae s.regular.products (a.map (twist hB)).tests] with ω h₁ h₂ h₃
  refine h₁.trans (h₂.trans (Eq.trans ?_ h₃.symm))
  refine Finset.prod_congr rfl fun k _ => congrArg ω (SchwartzMap.ext fun y => ?_)
  change Law.pull 0 Bᵀ _ (componentTest (N := 2) (a.l k) (a.f k)) y =
    componentTest (N := 2) (a.l k) (twist hB (a.f k)) y
  rw [Law.pull_apply,sub_zero,add_zero]
  rfl

theorem twist_place (Δ : ℝ) (R : Spacing) (f : RealTest) :
    twist hB (placeTest Δ R 0 f) = placeTest Δ R 0 (twist hB f) := by
  apply SchwartzMap.ext
  intro x
  rw [twist_apply,placeTest_apply,placeTest_apply,sub_zero,sub_zero,twist_apply]
  change R.val ^ (Δ-3) * f (R.val⁻¹ • Bᵀ.mulVec x) =
    R.val ^ (Δ-3) * f (Bᵀ.mulVec (R.val⁻¹ • x))
  rw [Matrix.mulVec_smul]

theorem turn_place (R : Spacing) (a : Block) :
    turn s hw hB (raw s.regular.products (a.place Δ R 0)) =
      raw s.regular.products ((a.map (twist hB)).place Δ R 0) := by
  have he : twist hB ∘ (placeTest Δ R 0 ∘ a.f) =
      placeTest Δ R 0 ∘ (twist hB ∘ a.f) := funext fun i => twist_place hB Δ R (a.f i)
  rw [turn_raw]
  exact congrArg (fun f => raw s.regular.products (Block.mk a.n a.l f)) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
