module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg.Scale
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Nested

/-! Predict differences of a normalized spin on a common translated
wall. Its normalization uses the original separation, even when the
actual location of the spin varies over the inner half of the box. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open Filter Synchronous QuantumFieldTheory.SpinField PhaseDiagram
open Planar.Scaling.Thermal
open Planar.Stress.Fixed (Observable IsBoundedObservable shift_dependsOn)
open Planar.Stress.Fixed.Construction.Displacement (inBox_bounded add_mem differences)
open Pairing (leg unit)
open Determinant (predict)
open Direction (moment)
open Line (moveBy moveBy_apply moveBy_add)
open Heated.Rigid.Ground (high_smul)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveRead

variable {β : ℝ}
local notation "ν" => XY.freeState β

theorem spin_leg (μ : Direction.Law) (s : ℕ) (v : Site) (k : Fin 2) :
    moveBy v (Step.spin (unit μ s) k) = leg μ s v k := by
  ext σ
  simp only [moveBy_apply,Step.spin,ContinuousMap.coe_mk,shift,add_zero,Pairing.leg_apply]

theorem spin_wall (hν : Detect.Row β ν) (ha : Determinant.AxialPower β)
    (p m : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∀ (v : Site) (k : Fin 2) (I : List (Fin 3)),
      I.length ≤ m → ∀ u ∈ box (s/8),
      moment ν p (predict β (move v (box (s/4-1)))
        (moveBy (v+u) (Step.difference I (Step.spin (unit ν s) k)))) ≤ C / (s:ℝ)^I.length := by
  obtain ⟨C,hC,h⟩ := Moment.Leg.at_div hν ha 8 (by decide) p m hp
  obtain ⟨s₀,B,hB,hb⟩ := Moment.shifted
  obtain ⟨n,F,hF,hf⟩ := Moment.compare
  refine ⟨F*B*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (8*(s₀+n+m+1))] with s hs hs' v k I hI u hu
  let X := Step.spin (unit ν s) k
  let Y := Step.difference I X
  have hx : DependsOn X (box 0 : Set Site) := fun _ _ e =>
    congrArg (fun z => z / unit ν s) (Moment.Leg.supported k 0 e)
  have hy : DependsOn Y (box (s/8) : Set Site) := (differences_local hν
    (inBox_bounded ν (IsBoundedObservable.of_continuous X.continuous) hx)
    I (by omega : 0 + I.length ≤ s/8)).dependsOn
  have hz : DependsOn (moveBy u Y) (box (s/4) : Set Site) := by
    refine (shift_dependsOn hy u).mono (Finset.coe_subset.mpr ?_)
    intro y hmem
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hmem
    exact Critical.Cut.box_subset (by omega : s/8+s/8 ≤ s/4) (add_mem hu hz)
  have he : (X : Observable) = (unit ν s)⁻¹ • (fun σ : SpinConfiguration 2 => (σ 0).val k) := by
    funext σ
    exact (inv_mul_eq_div ..).symm
  have ht := hb hν (s/8) (s/4) p Y u (by omega) (by omega) (by omega)
    (Critical.Cut.box_subset (by omega) hu) hp Y.continuous hy
  rw [moveBy_add]
  refine ((hf hν).predict_infinite v (by omega) hp hz).trans
    ((mul_le_mul_of_nonneg_left ht hF.le).trans ?_)
  change F * (B * Heated.Rigid.Truncate.high β p (differences I X) (s/8)) ≤ _
  rw [he,Moment.Leg.differences_smul,high_smul _ _ hp,abs_inv,abs_of_pos (Moment.Leg.positive hν s)]
  have hq : Heated.Rigid.Truncate.high β p (differences I (fun σ => (σ 0).val k)) (s/8)
      ≤ unit ν s * (C / (s:ℝ)^I.length) := (hs k I hI).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((inv_mul_le_iff₀ (Moment.Leg.positive hν s)).mpr hq) hB.le) hF.le).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
