module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Margin


/-! Transport the hard cutoff and every child integral without moving its dimensionless cutoff parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

open Network Network.Flow
open QFTInfra.Foundation (Point radius)
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Arc (Jet)
open Critical (Spacing)
open Selection.Return.Local.Response
open MeasureTheory
open Placement (place)
open Mark (Interior)
open Letter.Period.Magnetic.Short (locations)
open Insertion (hard)
open scoped Classical

attribute [local instance] jetGroup jetSpace jetComplete

variable {κ : Type} {F : Network.Flow.Frame κ} {n : ℕ}
    {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}
    {D : Data n} (R : Rule F P H D) {O : Family}

def Away (O : Family) (t : ℝ) (y : Vector) :=
  ∀ i, t * (O.2 i).first < QFTInfra.Foundation.radius (y - locations O i)

theorem place_away (O : Family) (t : ℝ) (c : Vector) (d : Spacing) (x : Vector) :
    Away (place c d O) t (c + d.val • x) ↔ Away O t x := by
  refine forall_congr' fun i => ?_
  change t * (Placement.shift c ((O.2 i).scale d)).first <
    QFTInfra.Foundation.radius (c + d.val • x - (Initial.Place.act (c,d) (O.2 i)).center) ↔ _
  rw [Placement.first_shift,Network.Flow.Item.first_scale,Initial.Place.center]
  change t * (d.val * (O.2 i).first) <
    QFTInfra.Foundation.radius (c + d.val • x - (d.val • locations O i + c)) ↔ _
  rw [add_comm c,add_sub_add_right_eq_sub,← smul_sub,Stress.Geometry.radius_smul d.property.le,
    mul_left_comm,mul_lt_mul_iff_right₀ d.property]

theorem Away.ne {t : ℝ} {x : Vector} (h : Away O t x) (ht : 0 < t) :
    ∀ i, locations O i ≠ x := by
  intro i hi
  have hs := h i
  rw [hi,sub_self,show QFTInfra.Foundation.radius (0:Vector) = 0 by
    simp [QFTInfra.Foundation.radius]] at hs
  exact (mul_pos ht (O.2 i).first_pos).not_gt hs

include R

theorem clipped_exchange {I O : Family} (h : Reorders I O) (t : ℝ) (y : Vector) :
    D.clipped I t y = D.clipped O t y := by
  have he := h.forall (fun z => t * z.first < QFTInfra.Foundation.radius (y-z.center))
  unfold Data.clipped hard
  by_cases hh : ∀ i, t*(I.2 i).first < QFTInfra.Foundation.radius (y-(I.2 i).center)
  · rw [ite_eq_left hh,ite_eq_left (he.mp hh),R.swap _ _ h]
  rw [ite_eq_right hh,ite_eq_right (he.not.mp hh)]


theorem clipped_place (ho : Interior O) (c : Vector) (d : Spacing) {t : ℝ}
    (ht : 0 < t) (x : Vector) :
    d.val^3 • D.clipped (place c d O) t (c + d.val • x) =
      D.clipped O t x := by
  have he := place_away O t c d x
  have hh (A : Family) (y : Vector) :
      D.clipped A t y = if Away A t y then D.density A y else 0 := by
    unfold Data.clipped hard
    split
    · exact (ite_eq_left (show Away A t y from by assumption)).symm
    exact (ite_eq_right (show ¬ Away A t y from by assumption)).symm
  rw [hh,hh]
  by_cases h : Away O t x
  · rw [ite_eq_left (he.mpr h),ite_eq_left h]
    exact R.affine O ho x (h.ne ht) c d
  rw [ite_eq_right (he.not.mpr h),ite_eq_right h,smul_zero]

theorem child_integral (ho : Interior O) (c : Vector) (d : Spacing) (r : ℝ)
    {t : ℝ} (ht : 0 < t) :
    (∫ y in Metric.ball c (d.val*r), D.clipped (place c d O) t y) =
      ∫ y in cube r, D.clipped O t y := by
  rw [← integral_indicator measurableSet_ball,UniqueCFT.Rigidity.Ward.integral_shift_scale _ c d.property,
    ← integral_smul,← integral_indicator (show MeasurableSet (cube r) from measurableSet_ball)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he : c + d.val • y ∈ Metric.ball c (d.val*r) ↔ y ∈ cube r := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg d.property.le,
      mul_lt_mul_iff_right₀ d.property,mem_cube]
  dsimp only
  by_cases h : y ∈ cube r
  · rw [Set.indicator_of_mem (he.mpr h),Set.indicator_of_mem h]
    exact clipped_place R ho c d ht y
  rw [Set.indicator_of_notMem (he.not.mpr h),Set.indicator_of_notMem h,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end
