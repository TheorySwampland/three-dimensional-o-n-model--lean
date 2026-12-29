module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Integral
import Mathlib.Tactic.Ring

/-! The open packet is an integral of individual Laplace vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

def piece (q : ℝ) (g : ℝ → ℝ) (w : ℂ) (y : ℝ) : Plane.H q :=
  (g y : ℂ) • Plane.wave q (-I*(w*y))

theorem up (hz : 0 < z.im) {y : ℝ} (hy : 0 < y) :
    0 < (-I*(z*y)).re := by simpa using mul_pos hz hy

theorem piece_integrable (hq : 0 < q) (hg : Continuous g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) (hz : 0 < z.im) : Integrable (piece q g z) := by
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport g) ?_).mp ?_
  · intro x hx
    by_contra he
    exact hx (by simp [piece,image_eq_zero_of_notMem_tsupport he])
  refine ContinuousOn.integrableOn_compact hc.isCompact
    ((continuous_ofReal.comp hg).continuousOn.smul ?_)
  exact (Plane.analytic hq).continuousOn.comp
    (show Continuous (fun y : ℝ => -I*(z*y)) by fun_prop).continuousOn
    (fun _ hy => up hz (hp hy))

theorem vector_open (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) (hz : 0 < z.im) :
    vector q g z = ∫ y, piece q g z y := by
  have hn : z ≠ 0 := norm_pos_iff.mp (hz.trans_le (im_le_norm _))
  let F := fun (y x : ℝ) => (g y:ℂ) * Complex.exp (I * (z*x) * y)
  have hf : Measurable (Function.uncurry F) :=
    (show Continuous (Function.uncurry F) by
      have h := hg.continuous
      unfold F Function.uncurry
      fun_prop).measurable
  apply Lp.ext
  refine (vector_value hq hg hc hp hz.le hn).trans
    (integral_apply (piece_integrable hq hg.continuous hc hp hz) hf ?_).symm
  filter_upwards with y
  by_cases hy : y ∈ tsupport g
  · filter_upwards [Lp.coeFn_smul (g y:ℂ) (Plane.wave q (-I*(z*y))),
      Plane.wave_value hq (up hz (hp hy))] with x hx hx'
    unfold piece F
    rw [hx,Pi.smul_apply,smul_eq_mul,hx',Plane.point]
    congr 2
    ring
  simp [piece,image_eq_zero_of_notMem_tsupport hy,F]
  exact Lp.coeFn_zero ℂ 2 (weight q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
end
