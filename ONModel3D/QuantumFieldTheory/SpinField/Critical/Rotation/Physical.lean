module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector
public import NonzeroQFT.InsertionRealFrame
import Mathlib.Analysis.Complex.Schwarz

/-! Write the common tube in physical coordinates and bound one
translated matrix element on a disk about the origin. The time axis
and the direction of translation are independent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Metric Set NonzeroQFT
open scoped InnerProductSpace
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateTubeMargin twoPointTubeCoordinates
   differentiable_twoPointTubeCoordinates coordinateTubeMargin_twoPointTubeCoordinates
   shiftProbe)

variable {N : ℕ+} {M : MomentFamily N} {i : Fin 3}
  (h : Reflected M (coordinateFieldMirror i))

def physical (z : Fin 3 → ℂ) := tube h (twoPointTubeCoordinates i z)

theorem physical_diff : DifferentiableOn ℂ (physical h) {z | 0 < coordinateTubeMargin i z} :=
  (tube_diff h).comp (differentiable_twoPointTubeCoordinates i).differentiableOn
    (by intro z hz; simpa only [mem_ofPred_eq,coordinateTubeMargin_twoPointTubeCoordinates] using hz)

theorem physical_bound (hr : JointMirrors M) (z : Fin 3 → ℂ) : ‖physical h z‖ ≤ 1 :=
  tube_contracts h hr _

theorem physical_real (hr : JointMirrors M) (d : Point 2) (hd : 0 ≤ d i) :
    physical h (fun j => (d j : ℂ)) = realOrbit h (physicalRealTranslation i d hd) := by
  rw [physical,← realTranslationPoint_physicalRealTranslation _ _ hd,tube_real h hr]
  rfl

theorem physical_smearing (hr : JointMirrors M) (d : Point 2) (hd : 0 ≤ d i)
    {k : ℕ} {f : Fin k → RealTest} (a : Fin k → Fin N)
    (hf : tsupport ⇑(productTest f) ⊆ half (coordinateFieldMirror i) k)
    (hg : tsupport ⇑(productTest (fun j => shiftProbe d (f j))) ⊆ half (coordinateFieldMirror i) k) :
    physical h (fun j => (d j : ℂ)) (smearing h a f) =
      smearing h a (fun j => shiftProbe d (f j)) := by
  rw [physical_real h hr d hd]
  apply orbit_smearing h _ _ _ hf hg
  rw [orbitOffset_val i (NNReal.coe_nonneg _),axis,
    coordinatePacketTransverse_physicalRealTranslation,shift_productTest]

def cutLine (i j : Fin 3) (δ : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  fun k => ((2*δ) • axis i k : ℝ) + z * (axis j k : ℂ)

theorem cutLine_real (i j : Fin 3) (δ t : ℝ) :
    cutLine i j δ t = fun k => (((2*δ) • axis i + t • axis j) k : ℂ) := by
  funext k
  simp [cutLine]

theorem cutLine_margin (i j : Fin 3) {δ : ℝ} {z : ℂ} (hz : ‖z‖ < δ) :
    0 < coordinateTubeMargin i (cutLine i j δ z) := by
  have hδ := (norm_nonneg z).trans_lt hz
  have h₁ (k : Fin 3) : |(cutLine i j δ z k).im| = if k = j then |z.im| else 0 := by
    by_cases h : k = j <;> simp [cutLine,axis,h]
  rw [coordinateTubeMargin]
  simp_rw [h₁]
  by_cases he : i = j
  · subst j
    simp [cutLine,axis]
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
  · simp [cutLine,axis,he,Ne.symm he]
    linarith [Complex.abs_im_le_norm z]

theorem cutLine_norm (hr : JointMirrors M) (j : Fin 3) {δ t : ℝ}
    (ht : |t| < δ) (u v : h.gram.Space) :
    ‖⟪u,physical h (cutLine i j δ t) v⟫_ℂ - ⟪u,physical h (cutLine i j δ 0) v⟫_ℂ‖ ≤
      (2 * (‖u‖ * ‖v‖) / δ) * |t| := by
  let g (z : ℂ) := ⟪u,physical h (cutLine i j δ z) v⟫_ℂ
  have hline : Differentiable ℂ (cutLine i j δ) :=
    differentiable_pi.mpr fun k => by unfold cutLine; fun_prop
  have hd : DifferentiableOn ℂ g (ball 0 δ) := by
    have ha := (physical_diff h).comp (s := ball (0:ℂ) δ) hline.differentiableOn
      (fun z hz => cutLine_margin i j (by simpa using hz))
    exact (innerSL ℂ u).differentiable.comp_differentiableOn
      (ha.clm_apply (differentiableOn_const _))
  have hb (z : ℂ) : ‖g z‖ ≤ ‖u‖ * ‖v‖ := by
    apply (norm_inner_le_norm ..).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (ContinuousLinearMap.le_of_opNorm_le _ (physical_bound h hr _) _).trans (one_mul _).le
  have hmap : MapsTo g (ball 0 δ) (closedBall (g 0) (2 * (‖u‖ * ‖v‖))) := by
    intro z _
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (hb z) (hb 0))
  have ht' : (t:ℂ) ∈ ball (0:ℂ) δ := by simpa using ht
  simpa only [dist_eq_norm,sub_zero,Complex.norm_real,Real.norm_eq_abs] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmap ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
