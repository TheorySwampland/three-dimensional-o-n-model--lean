module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Visit.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Perturb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! When the external unit is at least one, work on the original
lattice by changing the center and width of the logarithmic profile.
No comparison of the scalar coefficients is required for this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

theorem rescale (h : Range B ρ L c x m) (hb : 1 ≤ B) (s : Shape B ρ L c ω) :
    Range 1 (ρ/B) (B*L) (B • c) x (2*m) ∧
      Shape 1 (ρ/B) (B*L) (B • c) ω := by
  have hp := h.positive
  have hl := zero_lt_one.trans_le h.size
  have hr := h.unit.1
  have hd := (div_le_self hr.le hb).trans h.unit.2
  have h₀ := (abs_nonneg _).trans h.small
  have h₁ := (le_abs_self _).trans h.small
  constructor
  · refine ⟨one_pos,⟨div_pos hr hp,hd⟩,one_le_mul_of_one_le_of_one_le hb h.size,
      by linarith only [hd],by rw [log_one,abs_zero]; positivity,?_,?_,?_,by
        linarith only [h.support,h₀]⟩
    · rw [log_div hr.ne' hp.ne']
      linarith only [h.narrow,h₁]
    · rw [log_mul hp.ne' hl.ne']
      linarith only [h.wide,h₁]
    have hc : depth (B • c) ≤ B*depth c := by
      rw [depth,depth,norm_smul,Real.norm_of_nonneg hp.le,mul_add,mul_one]
      exact add_le_add hb le_rfl
    have he := log_le_log (depth_pos _) hc
    rw [log_mul hp.ne' (depth_pos c).ne'] at he
    linarith only [he,h.center,h₁]
  refine ⟨fun y => ?_,fun y z hy => ?_⟩
  · have he : y-B • c = B • (B⁻¹ • y-c) := by rw [smul_sub,smul_inv_smul₀ hp.ne']
    have hh : level 1 (ρ/B) (B*L) (B • c) y = level B ρ L c y := by
      rw [level,level,inv_one,one_smul,he,Stress.Geometry.radius_smul hp.le,
        log_one,log_div hr.ne' hp.ne',show (B * radius (B⁻¹ • y - c))^2 / (4 * (B*L)^2) =
          radius (B⁻¹ • y - c)^2/(4*L^2) by field_simp]
      ring
    rw [hh]
    exact s.height y
  rw [div_one]
  exact (s.smooth y z (hy.trans hb)).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (div_nonneg dist_nonneg hp.le) (div_le_self dist_nonneg hb)
      (by norm_num)) (by norm_num))

theorem test_change (h : Test B x g) (hb : 1 ≤ B) (y z : Point 2) :
    |g y-g z| ≤ dist y z^(1/8:ℝ) :=
  (h.smooth y z).trans (rpow_le_rpow (div_nonneg dist_nonneg (zero_le_one.trans hb))
    (div_le_self dist_nonneg hb) (by norm_num))

theorem test_continuous (h : Test B x g) (hb : 1 ≤ B) : Continuous g :=
  regular_continuous (K := 1) (fun y z _ => by rw [one_mul]; exact test_change h hb y z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
