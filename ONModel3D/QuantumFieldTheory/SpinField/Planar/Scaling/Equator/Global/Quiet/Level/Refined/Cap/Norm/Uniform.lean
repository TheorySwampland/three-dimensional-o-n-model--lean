module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Sign
import Mathlib.Tactic.FunProp

/-! The Euclidean second moment is independent of chart size. In
contrast, the reflected second moment uses opposite dilations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm

open Critical MeasureTheory Real Filter Set
open Cap.Scalar (Test Quadrant)
open Level.Even.Sign (antipode)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Cayley (joint pairing curve original tilted)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {c Δ s : ℝ} (d : Scalar.Law Q c Δ) (a : Quadrant Q c)

def product (x y : ℝ) := ((x*y:ℝ):ℂ)

theorem measurable : Measurable (Function.uncurry product) := by
  change Measurable (fun z : ℝ × ℝ => ((z.1*z.2:ℝ):ℂ))
  fun_prop

theorem joint_inner (f g : RealTest) :
    Cayley.joint Q c product f g = (⟪reading d.unit f,reading d.unit g⟫_ℝ:ℂ) := by
  rw [Level.Even.inner_eq,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [reading_ae d.unit f,reading_ae d.unit g] with w hw hw'
  rw [hw,hw']
  rfl

theorem size (hs : s ∈ Ioc (0:ℝ) 1) :
    ‖reading d.unit (curve d a s).val.f‖ = ‖reading d.unit (original d a).f‖ := by
  let f := (tilted d a hs.1).f
  have he : Cayley.joint Q c product (curve d a s).val.f (curve d a s).val.f =
      Cayley.joint Q c product f f := by
    refine Eq.trans ?_ ((d.tilts (-(π/2))).integral_comp (tiltField (-(π/2))).measurableEmbedding
      (fun w => product (Level.value c f w) (Level.value c f w)))
    exact integral_congr_ae (.of_forall fun w => congrArg₂ product
      (Cayley.plain d a hs w) (Cayley.plain d a hs w))
  unfold f tilted at he
  rw [Cayley.joint_invert d _ _ product measurable,Cayley.joint_resize d,
    joint_inner d,joint_inner d,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective he)

theorem pair_eq (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (f : RealTest) :
    pairing Q c product f f = (Quarter.reflection (reading d.unit f) : ℂ) := by
  rw [Quarter.reflection,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [reading_ae d.unit f,
    hr.quasiMeasurePreserving.ae_eq_comp (reading_ae d.unit f)] with w hw hw'
  simp only [Function.comp_apply] at hw'
  simp only [product,mul_comm,hw,hw']

theorem compared (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hs : s ∈ Ioc (0:ℝ) 1) :
    Quarter.reflection (reading d.unit (curve d a s).val.f) =
      ⟪reading d.unit ((Cayley.radial d (original d a)).resize d.scales (inv_pos.mpr hs.1)).f,
        reading d.unit ((original d a).resize d.scales hs.1).f⟫_ℝ := by
  have h := Cayley.opposite d a a product hs hs measurable
  rw [pair_eq d hr,joint_inner d] at h
  exact Complex.ofReal_injective h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm
