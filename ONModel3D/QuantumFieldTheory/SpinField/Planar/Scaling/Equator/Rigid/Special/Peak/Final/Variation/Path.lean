module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On paths whose spatial and parameter derivatives commute, the transported
field is a compact curve. This property is checked for both source paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Filter Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile (gain codim)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Transport
open Source.Expansion (affine)
open Source.Insertion (Curve Tangent driveTest drive drift)
open QFTInfra.Foundation (Point)
open scoped Topology

variable {F : Frame} {a : Velocity} {ω b W f g : Point 2 → ℝ}
    {u v p q : ℝ → Point 2 → ℝ}

open Along (kappa change)

structure Path (u v : ℝ → Point 2 → ℝ) : Prop extends Curve u v where
  spatial : ∀ a, Along (fun t => transport a (u t)) (fun t => transport a (v t))

def velocity (F : Frame) (a : Velocity) (f g ω b : Point 2 → ℝ) :=
  Ward.variation F a g ω - (fun x => Source.Insertion.drift F.ν (F.t + ω x) * b x) * a.weight * f

theorem Path.ward (h : Path u v) (hν : IsFreeBoundaryState betaChi F.ν)
    (ho : Continuous ω) (hb : Continuous b) (a : Velocity) :
    Curve (fun t => Ward.variation F a (u t) (affine ω b t))
      (fun t => velocity F a (u t) (v t) (affine ω b t) b) := by
  have hl := (h.spatial a).sub (((Along.optical hν ho hb).const_mul
    (Ward.weight_continuous a)).mul (Along.of_curve h.toCurve))
  have he : Along (fun t => Ward.variation F a (u t) (affine ω b t))
      (fun t => velocity F a (u t) (v t) (affine ω b t) b) := by
    convert! hl using 1
    · funext t x
      simp only [Ward.variation,transport,kappa,Pi.sub_apply,Pi.mul_apply]
      ring
    funext t x
    simp only [velocity,Ward.variation,transport,kappa,Along.change,Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
    ring
  refine ⟨he.value,he.slope,he.has,?_⟩
  obtain ⟨K,hK,hk⟩ := h.compact
  refine ⟨K,hK,fun t x hx => ?_⟩
  have hv : u t =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact (hk t y hy).1
  have hw : v t =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact (hk t y hy).2
  simp [velocity,Ward.variation,(hk t x hx).1,(hk t x hx).2,hv.fderiv_eq,hw.fderiv_eq]

theorem transport_continuous (a : Velocity) (hf : ContDiff ℝ 1 f) :
    Continuous (transport a f) :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply (Ward.value_continuous a)).neg

theorem affinePath (hf : ContDiff ℝ 1 f) (hf' : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hg' : HasCompactSupport g) : Path (affine f g) (fun _ => g) := by
  have hh := Along.line hf.continuous hg.continuous
  refine ⟨⟨hh.value,hh.slope,hh.has,tsupport f ∪ tsupport g,hf'.isCompact.union hg'.isCompact,
    fun t x hx => ?_⟩,fun a => ?_⟩
  · rw [mem_union,not_or] at hx
    simp [affine,image_eq_zero_of_notMem_tsupport hx.1,image_eq_zero_of_notMem_tsupport hx.2]
  convert! Along.line (transport_continuous a hf) (transport_continuous a hg) using 1
  funext t x
  have h₁ := hf.differentiable one_ne_zero x
  have h₂ := hg.differentiable one_ne_zero x
  simp only [affine,transport,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    fderiv_add h₁ (h₂.const_smul t),fderiv_const_smul h₂ t,
    _root_.add_apply,_root_.smul_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
