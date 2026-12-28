module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split.Limit

/-! Comparison with the neutral charge-two reading. The discarded Fourier
coefficient has two equal-sign charges. The neutral coefficient, unlike
its transverse part, is nondecreasing in the longitudinal field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (tilt continuous_tilt)
open FixedCenter.Large.Plane (re_points im_points)
open Average.Rotor (X Y continuous_X continuous_Y)
open scoped Topology

variable {h k : ℝ} {L : Side}

theorem neutral_limit (hh : 0 < h) (x : Site) :
    Tendsto (fun L : Side => Split.triple (rotor L hh.le) 0 (project L x) (project L x))
      atTop (𝓝 (Charge.kernel (state h) x)) := by
  simpa only [Bridge.fourPoint,Charge.kernel,sq,div_mul_div_comm] using Split.triple_limit hh x x

theorem neutral_mono (hh : 0 < h) (hk : h ≤ k) (x : Site) :
    Charge.kernel (state h) x ≤ Charge.kernel (state k) x := by
  refine le_of_tendsto_of_tendsto' (neutral_limit hh x)
    (neutral_limit (hh.trans_le hk) x) fun L => ?_
  unfold Split.triple Average.Rotor.read
  rw [XY.fourier_eq,XY.fourier_eq]
  refine XY.comparison _ (rotor L hh.le).rate_nonneg ?_ _ _ _
  intro e
  cases e
  · exact le_rfl
  · exact hk

theorem periodic_sine_neutral (hh : 0 ≤ h) (z : Cube L) :
    2 * periodicSine L h z ≤ Split.triple (rotor L hh) 0 z z := by
  let p : XY.Charge (Cube L) := XY.evaluation z * XY.evaluation z * XY.evaluation 0 ^ 2
  let F (σ : Cube L → Spin 2) := XY.re (p (XY.points (Cube L) σ))
  let G (σ : Cube L → Spin 2) := (X 0 σ * X z σ) * (Y 0 σ * Y z σ)
  have hd (i : Cube L) : Continuous fun σ : Cube L → Spin 2 => XY.points (Cube L) σ i :=
    XY.point.continuous.comp (continuous_apply i)
  have hf : Continuous F := XY.continuous_re.comp (((hd z).mul (hd z)).mul ((hd 0).pow 2))
  have hg : Continuous G :=
    ((continuous_X 0).mul (continuous_X z)).mul ((continuous_Y 0).mul (continuous_Y z))
  have hn : 0 ≤ LeeYang.mean (tilt betaChi (project L) 0 h) F := by
    have ht := (rotor L hh).read_nonneg p
    rw [Average.Rotor.read_spin,rotor_spin] at ht
    exact ht
  have hi (a : Circle) : XY.im (a * a) = 2 * (XY.re a * XY.im a) := by
    change (a.val * a.val).im = 2 * (a.val.re * a.val.im)
    rw [Complex.mul_im]
    ring
  have he : (fun σ : Cube L → Spin 2 =>
      XY.re ((XY.evaluation z * XY.evaluation z / XY.evaluation 0 ^ 2 :
        XY.Charge (Cube L)) (XY.points (Cube L) σ))) = fun σ => F σ + 8 * G σ := by
    funext σ
    change XY.re ((XY.points (Cube L) σ z * XY.points (Cube L) σ z) /
      XY.points (Cube L) σ 0 ^ 2) = XY.re ((XY.points (Cube L) σ z * XY.points (Cube L) σ z) *
      XY.points (Cube L) σ 0 ^ 2) + 8 * G σ
    rw [sq,XY.real_div,XY.real_mul (_ * _) (_ * _),hi,hi,re_points,im_points,re_points,im_points]
    unfold G X Y
    ring
  rw [Split.triple,Average.Rotor.read_spin,rotor_spin,he,
    LayerBridge.Capacity.mean_add _ hf (hg.const_mul 8) (continuous_tilt ..),
    LayerBridge.Capacity.mean_const_mul]
  change 2 * (4 * LeeYang.mean (tilt betaChi (project L) 0 h) G) ≤ _
  linarith only [hn]

theorem sine_neutral (hh : 0 < h) (x : Site) : 2 * sine h x ≤ Charge.kernel (state h) x :=
  le_of_tendsto_of_tendsto' ((sine_limit hh x).const_mul 2) (neutral_limit hh x)
    (fun _ => periodic_sine_neutral hh.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
