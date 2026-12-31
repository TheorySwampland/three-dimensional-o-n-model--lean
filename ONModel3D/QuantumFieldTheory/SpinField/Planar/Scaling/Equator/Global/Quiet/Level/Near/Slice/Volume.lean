module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Radial.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Energy
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radial volume formulas in the three-dimensional test space and
on its transverse plane. The two corresponding weighted moments
of a decaying source are integrable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Radial (factor)

local notation "E" => EuclideanSpace ℝ (Fin 3)

theorem norm_eq (x : Point 2) : ‖(WithLp.toLp 2 x : E)‖ = radius x := by
  rw [EuclideanSpace.norm_eq,radius]
  simp only [Real.norm_eq_abs,sq_abs]

theorem volume_formula (f : ℝ → ℝ) :
    (∫ x : Point 2, f (radius x)) = 4*π * ∫ r in Ioi (0:ℝ), r^2 * f r := by
  have hvol : (volume : Measure (E)).real (Metric.ball (0 : E) 1) = π*4/3 := by
    rw [Measure.real_def,EuclideanSpace.volume_ball_fin_three]
    norm_num [ENNReal.toReal_ofReal (show 0 ≤ π*4/3 by positivity)]
  have hdim : Module.finrank ℝ (E) = 3 := finrank_euclideanSpace_fin
  have he := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Point 2)).measurableEmbedding (fun x => f ‖x‖)
  have h : (∫ x : Point 2, f (radius x)) = ∫ x : E, f ‖x‖ := by
    refine Eq.trans ?_ he
    exact integral_congr_ae (.of_forall fun x => congrArg f (norm_eq x).symm)
  rw [h,integral_fun_norm_addHaar,hdim,hvol]
  simp only [Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem volume_integrable (f : ℝ → ℝ) :
    Integrable (fun x : Point 2 => f (radius x)) ↔
      IntegrableOn (fun r => r^2 * f r) (Ioi (0:ℝ)) := by
  have hdim : Module.finrank ℝ (E) = 3 := finrank_euclideanSpace_fin
  have he : Integrable (fun x : E => f ‖x‖) ↔ _ := integrable_fun_norm_addHaar volume
  rw [hdim] at he
  refine Iff.trans ?_ (show Integrable (fun x : E => f ‖x‖) ↔ _ by
    simpa only [Nat.reduceSub,smul_eq_mul] using he)
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Point 2)).measurableEmbedding]
  exact integrable_congr (.of_forall fun x => congrArg f (norm_eq x).symm)

theorem plane_formula (f : ℝ → ℝ) :
    (∫ p : Plane, f ‖p‖) = 2*π * ∫ r in Ioi (0:ℝ), r*f r := by
  have hvol : (volume : Measure Plane).real (Metric.ball 0 1) = π := by
    rw [Measure.real_def,EuclideanSpace.volume_ball_fin_two]
    norm_num [ENNReal.toReal_ofReal Real.pi_pos.le]
  have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  rw [integral_fun_norm_addHaar,hdim,hvol]
  simp only [Nat.reduceSub,pow_one,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc]

theorem plane_integrable (f : ℝ → ℝ) :
    Integrable (fun p : Plane => f ‖p‖) ↔ IntegrableOn (fun r => r*f r) (Ioi (0:ℝ)) := by
  have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  simpa only [hdim,Nat.reduceSub,pow_one,smul_eq_mul] using
    (integrable_fun_norm_addHaar (volume : Measure Plane) (f := f))

theorem first {d : ℝ} (hd : 1 < d) :
    IntegrableOn (fun r => r*factor d r) (Ioi (0:ℝ)) :=
  (plane_integrable _).mp (MirrorCap.Shift.plate_integrable hd)

theorem second {d : ℝ} (hd : 3/2 < d) :
    IntegrableOn (fun r => r^2*factor d r) (Ioi (0:ℝ)) :=
  (volume_integrable _).mp (Sphere.weight_integrable hd)

theorem singular {d : ℝ} (hd : 1 < d) :
    Integrable (fun x : Point 2 => factor d (radius x) / radius x) := by
  refine (volume_integrable (fun r => factor d r/r)).mpr ((first hd).congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h : 0 < r := hr
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice
