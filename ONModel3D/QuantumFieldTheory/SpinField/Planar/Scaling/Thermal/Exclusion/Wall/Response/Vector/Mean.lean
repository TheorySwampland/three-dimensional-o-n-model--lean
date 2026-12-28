module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Cube

/-! A quarter turn interchanges the expected absolute values of the
two predicted coordinates. A cut at the inner cube bounds their sum
even in the larger free volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Prediction (Probe)
open Stress.Fixed (IsBoundedObservable IsScalarProbe prediction predictionWall gibbsAverage)
open Stress.Fixed.Construction (freeCube prediction_wall wall_dependsOn)
open scoped ComplexConjugate

variable {l m : ℕ} {Y : Probe} {x : Site} {i : Fin 2}

open Stress.Fixed (integral_freeCube_rotate)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost cube_comparison)

theorem quarter (hY : IsScalarProbe Y) (hs : DependsOn Y (box (l/2) : Set Site))
    (hx : x ∈ box (l/2)) (hl : 0 < l) :
    prediction (leg Y x 1) l = prediction (leg Y x 0) l := by
  let u : Circle := ⟨Complex.I, by change Complex.I ∈ Metric.sphere (0 : ℂ) 1; simp⟩
  let W := joint Y x l
  have hw := joint_wall hY hs hx hl le_rfl
  have hc := continuous_joint hY hs hx hl le_rfl
  rw [prediction_wall (leg_bounded hY x 1).1,prediction_wall (leg_bounded hY x 0).1]
  have hd : DependsOn (fun σ => |(W σ).re|) (box l : Set Site) :=
    fun _ _ e => congrArg (fun z : ℂ => |z.re|) (hw.mono (Stress.Fixed.predictionWall_subset l) e)
  refine Eq.trans ?_ (integral_freeCube_rotate (Complex.continuous_re.comp hc).abs.measurable
    hd (XY.spinMul u))
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change |(joint Y x l σ).im| = |(joint Y x l (rotateConfig (XY.spinMul u) σ)).re|
  rw [joint_rotate hY, show (u:ℂ) = Complex.I from rfl]
  simp

theorem mean_bound {C : ℝ} (hC : 0 < C)
    (hcost : Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) C)
    (hY : IsScalarProbe Y) (hs : DependsOn Y (box (l/2) : Set Site))
    (hx : x ∈ box (l/2)) (hl : 0 < l) (hm : l ≤ m) (i : Fin 2) :
    (∫ σ, ‖joint Y x l σ‖ ∂(freeCube m).toMeasure) ≤
      2*C * prediction (leg Y x i) l := by
  let W (j : Fin 2) := gibbsAverage (box (l-1)) (leg Y x j)
  have hb (j : Fin 2) : IsBoundedObservable (W j) := (leg_bounded hY x j).gibbsAverage _
  have he (j : Fin 2) :
      (∫ σ, |W j σ| ∂(freeCube m).toMeasure) ≤ C * prediction (leg Y x j) l := by
    rw [prediction_wall (leg_bounded hY x j).1]
    have hd := wall_dependsOn hl (leg_bounded hY x j).1
      ((leg_local hs hx j).mono (Finset.coe_subset.mpr (Cut.box_subset (Nat.div_le_self l 2))))
    exact cube_comparison hcost hC hl hm (hb j)
      (hd.mono (Finset.coe_subset.mpr Finset.sdiff_subset))
  have hi (j : Fin 2) := ((hb j).integrable (freeCube m)).abs
  have hw := (continuous_joint hY hs hx hl le_rfl).norm
  refine (integral_mono (hw.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hi 0).add (hi 1)) (fun σ => Complex.norm_le_abs_re_add_abs_im _)).trans ?_
  rw [integral_add' (hi 0) (hi 1)]
  refine (add_le_add (he 0) (he 1)).trans_eq ?_
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;>
    simp only [quarter hY hs hx hl] <;> ring

theorem wired_bound {C : ℝ} (hC : 0 < C)
    (hcost : Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) C)
    (hY : IsScalarProbe Y) (hs : DependsOn Y (box (l/2) : Set Site))
    (hx : x ∈ box (l/2)) (hl : 0 < l) (hm : l < m) (i : Fin 2) :
    prediction (leg Y x i) m ≤
      score l m (4*m) * (2*C * prediction (leg Y x i) l) :=
  (prediction_le_joint hY x m i (continuous_joint hY hs hx hl hm.le)).trans
    ((norm_joint hl hm hY hs hx).trans
      (mul_le_mul_of_nonneg_left (mean_bound hC hcost hY hs hx hl hm.le i)
        (score_nonneg ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
