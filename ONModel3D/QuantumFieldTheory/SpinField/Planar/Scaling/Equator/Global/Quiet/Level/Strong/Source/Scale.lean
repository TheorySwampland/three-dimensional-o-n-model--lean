module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Inversion.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Spherical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Affine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dilation transports an upper-half source by the inverse motion of
its argument, with the volume and field powers combined. A common
bound on the new spherical weight works on both sides of unit scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future space)
open NonGaussian (betaChi)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {Δ c A : ℝ} {F : Point 2 → ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X : Lp ℝ 2 Q.toMeasure}

open Critical.Interaction (Scales)
open Inversion (denominator denominator_pos)
open Stress.Geometry (interaction_radius radius_smul)

variable {s : ℝ} (hs : 0 < s)

def dilated (Δ s : ℝ) (F : Point 2 → ℝ) (x : Point 2) :=
  s^(Δ-3) * F (s⁻¹ • x)

include hs in
theorem scale_weight {d : ℝ} (hd : 0 ≤ d) (x : Point 2) :
    s^(-d) * Sphere.weight d (s⁻¹ • x) ≤ (max s s⁻¹)^d * Sphere.weight d x := by
  have ht : radius (s⁻¹ • x) = s⁻¹ * radius x := by
    simp only [interaction_radius,radius_smul (inv_pos.mpr hs).le]
  have h₁ := denominator_pos x
  have h₂ := denominator_pos (s⁻¹ • x)
  have hm : 0 < max s s⁻¹ := hs.trans_le (le_max_left _ _)
  change s^(-d) * denominator (s⁻¹ • x) ^ (-d) ≤ (max s s⁻¹)^d * denominator x ^ (-d)
  rw [rpow_neg hs.le,← inv_rpow hs.le,rpow_neg h₂.le,rpow_neg h₁.le,
    ← div_eq_mul_inv,← div_eq_mul_inv,← div_rpow (inv_pos.mpr hs).le h₂.le,
    ← div_rpow hm.le h₁.le]
  refine rpow_le_rpow (div_pos (inv_pos.mpr hs) h₂).le ((div_le_div_iff₀ h₂ h₁).mpr ?_) hd
  rw [denominator,denominator,ht]
  calc
    _ = s⁻¹ + s * ((s⁻¹ * radius x)^2/4) := by field_simp
    _ ≤ max s s⁻¹ + max s s⁻¹ * ((s⁻¹ * radius x)^2/4) :=
      add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    _ = _ := by ring

include hs in
theorem dilated_upper (hΔ : Δ ≤ 3) (hA : 0 ≤ A) (h : Upper (3-Δ) A F) :
    Upper (3-Δ) ((max s s⁻¹)^(3-Δ) * A) (dilated Δ s F) := by
  have hp : 0 < s ^ (Δ-3) := rpow_pos_of_pos hs _
  constructor
  · refine contDiffOn_const.mul (h.smooth.comp (f := fun x : Point 2 => s⁻¹ • x) (by fun_prop) ?_)
    intro x hx
    exact mul_pos (inv_pos.mpr hs) (show 0 < x 0 from hx)
  · exact fun x => mul_nonneg hp.le (h.nonneg _)
  intro x
  unfold dilated
  refine (mul_le_mul_of_nonneg_left (h.le _) hp.le).trans ?_
  rw [mul_left_comm,mul_comm _ A,mul_assoc]
  have he : Δ-3 = -(3-Δ) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (scale_weight hs (sub_nonneg.mpr hΔ) x) hA

theorem stretch_value (f : RealTest) (x : Point 2) :
    Disk.stretch Δ (inv_pos.mpr hs) f x = dilated Δ s f x := by
  rw [Disk.stretch_apply,inv_rpow hs.le,inv_inv,dilated]

theorem stretch_exhaust {B : ℝ} (h : Upper (3-Δ) A F)
    (hD : Upper (3-Δ) B (dilated Δ s F)) :
    Exhausts Δ B (fun n => Disk.stretch Δ (inv_pos.mpr hs) (h.cut n))
      (future.indicator (dilated Δ s F)) := by
  have hp := Real.rpow_pos_of_pos hs (Δ-3)
  constructor
  · intro n
    refine ⟨(Disk.stretch_inside Δ (inv_pos.mpr hs) (D := future) (D' := future)
      (fun x hx => pos_of_mul_pos_right (show 0 < s⁻¹ * x 0 from hx) (inv_pos.mpr hs).le)
      ⟨Upper.cut_compact F n,h.cut_support n⟩).1,fun x => ?_⟩
    rw [stretch_value hs,dilated]
    exact mul_nonneg hp.le ((h.exhaust.window n).2 _)
  · intro n x
    rw [stretch_value hs,dilated,Upper.cut_apply,← mul_assoc]
    exact (mul_le_of_le_one_right (hD.nonneg x) (curb_le n _)).trans (hD.le x)
  intro x
  have hx : s⁻¹ • x ∈ future ↔ x ∈ future :=
    ⟨fun h => pos_of_mul_pos_right (show 0 < s⁻¹ * x 0 from h) (inv_pos.mpr hs).le,
      fun h => mul_pos (inv_pos.mpr hs) (show 0 < x 0 from h)⟩
  have he : future.indicator (dilated Δ s F) x =
      s^(Δ-3) * future.indicator F (s⁻¹ • x) := by
    by_cases he : x ∈ future
    · rw [indicator_of_mem he,indicator_of_mem (hx.mpr he),dilated]
    rw [indicator_of_notMem he,indicator_of_notMem (mt hx.mp he),mul_zero]
  rw [he]
  exact ((h.exhaust.tendsto (s⁻¹ • x)).const_mul _).congr fun n =>
    (stretch_value hs (h.cut n) x).symm

variable (hd : Scales Q Δ)

def scaledReading (X : Lp ℝ 2 Q.toMeasure) : Lp ℝ 2 Q.toMeasure :=
  Lp.compMeasurePreserving _ (Disk.scale_keeps hd hs).preserving X

theorem scaledReading_ae (X : Lp ℝ 2 Q.toMeasure) :
    ⇑(scaledReading hs hd X) =ᵐ[Q.toMeasure] X ∘ Disk.scaleField Δ hs :=
  Lp.coeFn_compMeasurePreserving X (Disk.scale_keeps hd hs).preserving

theorem dilated_reads (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A)
    (h : Upper (3-Δ) A F) (hX : DensityReads hu (future.indicator F) X) :
    DensityReads hu (future.indicator (dilated Δ s F)) (scaledReading hs hd X) := by
  let r := Disk.scale_keeps hd hs
  let R : Lp ℝ 2 Q.toMeasure →ₗᵢ[ℝ] Lp ℝ 2 Q.toMeasure :=
    Lp.compMeasurePreservingₗᵢ ℝ _ r.preserving
  have hD := dilated_upper hs (by linarith only [hΔ.2] : Δ ≤ 3) hA h
  refine ⟨_,_,stretch_exhaust hs h hD,?_⟩
  refine ((R.continuous.tendsto X).comp (hX.limit hΔ h.exhaust)).congr fun n => ?_
  apply Lp.ext
  refine (scaledReading_ae hs hd (reading hu (h.cut n))).trans
    ((r.preserving.quasiMeasurePreserving.ae_eq_comp (reading_ae hu (h.cut n))).trans ?_)
  refine EventuallyEq.trans (.of_forall fun w => ?_) (reading_ae hu _).symm
  change c * w (Disk.scaleTest Δ hs (componentTest 0 (h.cut n))) =
    c * w (componentTest 0 (Disk.stretch Δ (inv_pos.mpr hs) (h.cut n)))
  rw [Disk.scale_component Δ hs]

theorem scale_fieldSource
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hy : MemLp (fun w => exp (scaledReading hs hd X w)) 2 Q.toMeasure) :
    (Disk.scale_keeps hd hs).act (fieldSource hx) = fieldSource hy := by
  let r := Disk.scale_keeps hd hs
  have he : r.lift (Level.lift hx) = Level.lift hy := by
    apply Lp.ext
    refine (r.lift_ae _).trans
      ((r.preserving.quasiMeasurePreserving.ae_eq_comp (lift_ae hx)).trans ?_)
    refine EventuallyEq.trans ?_ (lift_ae hy).symm
    filter_upwards [scaledReading_ae hs hd X] with w hw
    rw [hw]
    rfl
  have ha : r.act (expVector hx) = expVector hy := by
    rw [expVector,expVector,r.act_project,he]
  change r.act _ = _
  rw [fieldSource,fieldSource,map_smul,← r.act.norm_map (expVector hx),ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
