module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Account
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both sensor families use one ball strictly inside the admissible
test support. No physical center is differentiated in this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}

namespace Box

variable (b : Box d u R ℓ x)
include b

theorem displacement :
    dist ((1/4:ℝ) • aim d x) ((tile d u R x).sample 0) ≤ 1/100 := by
  have ht : (tile d u R x).sample 0 = -(exp d.t*J d.s x u) • x := by
    rw [Tile.sample,Tile.source,smul_zero,add_zero]
    rfl
  have hh : (1/4:ℝ) • aim d x = -exp d.t • x := by
    rw [aim,smul_smul]
    congr 1
    ring
  have hj : J d.s x u ≤ 1+d.s*ℓ^2 := by
    refine (div_le_self (D_pos b.curvature_pos.le x).le
      (le_add_of_nonneg_right (mul_nonneg b.motion.1 (Q_nonneg b.curvature_pos.le _)))).trans ?_
    exact add_le_add_right b.coordinate 1
  have he : |exp d.t*J d.s x u-exp d.t| ≤ 3*(d.s*ℓ^2) := by
    rw [← mul_sub_one,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg
      (sub_nonneg.mpr (one_le_J b.curvature_pos.le b.motion x))]
    exact mul_le_mul b.exponent.2 (by linarith only [hj])
      (sub_nonneg.mpr (one_le_J b.curvature_pos.le b.motion x)) (by norm_num)
  rw [hh,ht,dist_eq_norm,← sub_smul,neg_sub_neg,norm_smul,Real.norm_eq_abs]
  have hp := b.curvature_pos
  have hr : ‖x‖ ≤ ℓ := by linarith only [b.radius,b.large]
  refine (mul_le_mul he hr (norm_nonneg _) (by positivity)).trans ?_
  have hk := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (show 1 ≤ ℓ by linarith only [b.large]) (by decide : 3 ≤ 4)) hp.le
  linarith only [hk,b.curvature]

theorem overlap :
    dist ((1/4:ℝ) • aim d x) (unit d u x • Patch.mark (tile d u R x) (unit d u x))+1/4 ≤
      unit d u x := by
  rw [Patch.mark,smul_inv_smul₀ b.wide.unit.ne']
  linarith only [b.displacement,b.unit_bound.1]

theorem contains (hv : ‖v‖ ≤ 1) :
    dist ((tile d u R x).sample v) ((1/4:ℝ) • aim d x) + 768*(tile d u R x).width ≤ 1/4 := by
  have hh := b.displacement
  rw [dist_comm] at hh
  have he := dist_triangle ((tile d u R x).sample v) ((tile d u R x).sample 0)
    ((1/4:ℝ) • aim d x)
  have hp := b.patch
  linarith only [he,hh,hp.drift hv,hp.size,b.sensor,hp.width]

theorem settings (hv : ‖v‖ ≤ 1) :
    Model.Settings d.t u d.s ℓ (side R) ((tile d u R x).source v) :=
  ⟨b.curvature_small,b.curvature_pos,b.valid.time,b.motion,by linarith only [b.large],
    ⟨b.extent.le,b.fits.trans (by norm_num)⟩,b.spatial hv⟩

theorem origin : ‖(tile d u R x).originAt‖ ≤ ℓ/10^4 := by
  change ‖-(u/Source.Gate.width d.s) • x‖ ≤ _
  rw [width_one b.curvature_pos b.one,div_one,neg_smul,norm_neg,norm_smul,
    Real.norm_of_nonneg b.motion.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) b.motion.2).trans b.radius

theorem probe : ‖Patch.mark (tile d u R x) (unit d u x)‖ ≤ ℓ/10^4 := by
  have he : Patch.mark (tile d u R x) (unit d u x) =
      -(Radial.speed u (Q d.s x)/Source.Gate.width d.s) • x := by
    rw [← b.geometry.mark d.t d.h,Patch.mark,Patch.mark,Tile.sample,Tile.sample,
      Tile.source,Tile.source,smul_zero,smul_zero,add_zero,add_zero]
    rfl
  rw [he,width_one b.curvature_pos b.one,div_one,neg_smul,norm_neg,norm_smul,
    Real.norm_of_nonneg b.geometry.positive_speed.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) b.geometry.variables.slow).trans b.radius

theorem length : ℓ^2 ≤ Profile.span d.s := by
  have h := sqrt_pos.mpr b.curvature_pos
  rw [span_eq b.curvature_pos b.one,← one_div,le_div_iff₀ h,
    ← sq_le_sq₀ (by positivity) zero_le_one,mul_pow,Real.sq_sqrt b.curvature_pos.le]
  linarith only [b.curvature]

theorem admissible {M : ℝ}
    (hr : Final.Moment.Range (unit d u x) 1 (Profile.span d.s) (tile d u R x).originAt
      (Patch.mark (tile d u R x) (unit d u x)) M) :
    Admissible (tile d u R x) (unit d u x) ℓ M (aim d x) :=
  ⟨b.wide,rfl,b.one,⟨(by norm_num : (1:ℝ)/2 ≤ 1).trans b.unit_bound.1,
    b.unit_bound.2.trans (by norm_num)⟩,hr,b.overlap,by linarith only [b.large],
    b.length,b.origin,b.probe,fun _ hv => b.settings hv⟩

omit b in
theorem regular :
    ∃ L ≥ (1:ℝ), ∀ {d u R ℓ x}, Box d u R ℓ x →
      (tile d u R x).Regular (1/4) L (aim d x) := by
  obtain ⟨L,hL,h⟩ := Patch.regular
  refine ⟨L,hL,?_⟩
  intro d u R ℓ x b
  have e := h b.patch
  exact ⟨e.curve,e.time,e.sensor,e.positive,e.fast,e.narrow,e.unit,e.cost,
    e.slow,e.bounded,fun _ hv => b.contains hv,e.variation⟩

end Box
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
