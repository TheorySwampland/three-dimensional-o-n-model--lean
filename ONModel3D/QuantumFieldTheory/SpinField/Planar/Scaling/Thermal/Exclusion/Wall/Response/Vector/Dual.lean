module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Shape

/-! Pairing with a bounded test of the outer wall commutes with
prediction of the inner leg on either of the two walls. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Prediction (Probe)
open Stress.Fixed (IsBoundedObservable IsScalarProbe prediction predictionWall gibbsAverage)
open Stress.Fixed.Construction (freeCube prediction_wall wall_dependsOn)
open scoped ComplexConjugate

variable {l m : ℕ} {Y : Probe} {x : Site} {i : Fin 2}

open Stress.Fixed (integral_wall_mul_gibbsAverage)
open Stress.Fixed.Construction (gibbsAverage_tower)

theorem pairing (hY : IsScalarProbe Y) (x : Site) (hl : 0 < l) (hm : l ≤ m)
    {H : Character} (hc : Continuous H) (hs : DependsOn H (predictionWall m)) :
    (∫ σ, (H σ * conj (joint Y x m σ)).re ∂(freeCube m).toMeasure) =
    ∫ σ, (H σ * conj (joint Y x l σ)).re ∂(freeCube m).toMeasure := by
  let W (j : Fin 2) (r : ℕ) := gibbsAverage (box (r-1)) (leg Y x j)
  have he (j : Fin 2) {d : Probe} (hd : IsBoundedObservable d)
      (ht : DependsOn d (predictionWall m)) :
      (∫ σ, d σ * W j m σ ∂(freeCube m).toMeasure) =
        ∫ σ, d σ * W j l σ ∂(freeCube m).toMeasure := by
    have hh := integral_wall_mul_gibbsAverage (hl.trans_le hm) hd ht
      ((leg_bounded hY x j).gibbsAverage (box (l-1)))
    rw [gibbsAverage_tower (Cut.box_subset (Nat.sub_le_sub_right hm _)) (leg_bounded hY x j)] at hh
    exact hh
  have hr : IsBoundedObservable (fun σ => (H σ).re) :=
    .of_continuous (Complex.continuous_re.comp hc)
  have hi : IsBoundedObservable (fun σ => (H σ).im) :=
    .of_continuous (Complex.continuous_im.comp hc)
  have hb (j : Fin 2) (r : ℕ) : IsBoundedObservable (W j r) :=
    (leg_bounded hY x j).gibbsAverage _
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add,joint]
  rw [integral_add ((hr.mul (hb 0 m)).integrable _) ((hi.mul (hb 1 m)).integrable _),
    integral_add ((hr.mul (hb 0 l)).integrable _) ((hi.mul (hb 1 l)).integrable _)]
  exact congrArg₂ (· + ·) (he 0 hr (fun _ _ e => congrArg Complex.re (hs e)))
    (he 1 hi (fun _ _ e => congrArg Complex.im (hs e)))


variable {δ : ℝ}

private theorem dual (hδ : 0 < δ) (z : ℂ) :
    ‖z‖ ≤ (z / ((δ + ‖z‖ : ℝ) : ℂ) * conj z).re + δ := by
  rw [div_mul_eq_mul_div,Complex.div_ofReal_re,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg δ]

private theorem bound (hδ : 0 < δ) (z : ℂ) : ‖z / ((δ + ‖z‖ : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left hδ.le)

theorem norm_joint (hl : 0 < l) (hm : l < m)
    (hY : IsScalarProbe Y) (hs : DependsOn Y (box (l/2) : Set Site)) (hx : x ∈ box (l/2)) :
    (∫ σ, ‖joint Y x m σ‖ ∂(freeCube m).toMeasure) ≤
      score l m (4*m) * ∫ σ, ‖joint Y x l σ‖ ∂(freeCube m).toMeasure := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let U := joint Y x m
  let H : Character := fun σ => U σ / ((δ + ‖U σ‖ : ℝ) : ℂ)
  have hu : Continuous U := continuous_joint hY hs hx hl hm.le
  have hH : Continuous H :=
    hu.div (Complex.continuous_ofReal.comp (continuous_const.add hu.norm))
      (fun σ => Complex.ofReal_ne_zero.mpr (by positivity))
  have hw : DependsOn H (predictionWall m) := fun _ _ he =>
    congrArg (fun z : ℂ => z / ((δ+‖z‖:ℝ):ℂ)) (joint_wall hY hs hx hl hm.le he)
  have hh : Rotates H := by
    intro u σ
    simp only [H,U,joint_rotate hY,norm_mul,Circle.norm_coe,one_mul,mul_div_assoc]
  have hi : Continuous (fun σ => (H σ * conj (U σ)).re) :=
    Complex.continuous_re.comp (hH.mul (Complex.continuous_conj.comp hu))
  have hi' := hi.integrable_of_hasCompactSupport (μ := (freeCube m).toMeasure)
    (.of_compactSpace _)
  refine (integral_mono (hu.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hi'.add (integrable_const δ)) (fun σ => dual hδ (U σ))).trans ?_
  rw [integral_add' hi' (integrable_const δ), integral_const, probReal_univ, one_smul]
  refine add_le_add ?_ le_rfl
  refine (pairing hY x hl hm.le hH hw).trans_le ?_
  exact compare hm (continuous_joint hY hs hx hl le_rfl) hH (joint_rotate hY x l) hh
    ((joint_wall hY hs hx hl le_rfl).mono (Stress.Fixed.predictionWall_subset _)) hw
    (fun σ => bound hδ (U σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
