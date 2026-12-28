module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.One
import ONModel3D.StatisticalMechanics.Stiffness.Plane.Volume

/-! Identify the one-colour marginal with the finite random-cluster
sum at an arbitrary nonnegative coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.End

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open Critical.AxialComparison
open Stress.Fixed.Construction.WallGate.Angle
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Tail
open XY.Current (internalBonds mem_internal)
open Exclusion.Delete.Single (likelihood continuous_likelihood)
open Classical

variable {Ω A : Finset Site} {β : ℝ}

private theorem marginal (β : ℝ) (h : A ⊆ Ω) (i : Fin 2) (P : Table A → Prop)
    (η : Pattern 2 Ω) :
    (∑ ω : BondState A,
      if P (ω i) then likelihood (fun _ => β) ω (fillRegion Ω XY.aligned η) else 0) =
      FK.trial (start Ω) (stop Ω) (fun _ => β)
        (fun b => P (b ∘ includeBond h)) (fun j => (η j).val i) := by
  let σ := fillRegion Ω XY.aligned η
  let p (j : Fin 2) (e : ↥(internalBonds A)) :=
    FK.chance β ((σ e.val.1).val j) ((σ (target e.val)).val j)
  let q (j) (b : Table A) := ∏ e, p j e (b e)
  have hq (j) : ∑ b, q j b = 1 := by
    have he : ∑ b, q j b = ∏ e, ∑ v, p j e v := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact he.trans (Finset.prod_eq_one fun _ _ => FK.chance_sum _ _ _)
  change (∑ ω : BondState A, if P (ω i) then ∏ j, q j (ω j) else 0) = _
  rw [FK.coordinate q hq i P, FK.trial_restrict _ _ _ (includeBond h) (includeBond h).injective]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : P b
  · rw [ite_eq_left hb, ite_eq_left hb]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [p, σ, fillRegion, dite_eq_left (h (mem_internal.mp e.property).1),
      dite_eq_left (h (mem_internal.mp e.property).2)]
    rfl
  · rw [ite_eq_right hb, ite_eq_right hb]

private theorem energy (hβ : 0 ≤ β) (η : Pattern 2 Ω) :
    ONModel3D.weight β Ω 0 η =
      Real.exp (LayerBridge.Capacity.exchange (start Ω) (stop Ω) (fun _ => β) η) := by
  rw [← Stiffness.PlaneSum.freeGraph_weight hβ Ω]
  change XY.angleWeight (NonGaussian.Bridge.freeGraph hβ Ω).charge (fun _ => β) 1 _ = _
  rw [← freeGraph_eq Ω hβ]
  simp only [LayerBridge.Capacity.exchange, XY.inner_eq]
  rfl

def scale (β : ℝ) (Ω : Finset Site) :=
  signCount ↥Ω * ∫ η, ONModel3D.weight β Ω 0 η ∂reference 2 Ω

theorem scale_pos (β : ℝ) (Ω : Finset Site) : 0 < scale β Ω :=
  mul_pos (signCount_pos _) (partition_pos _ _ _)

private theorem coordinate (hβ : 0 ≤ β) (h : A ⊆ Ω) (i : Fin 2) (P : Table A → Prop) :
    scale β Ω *
      (∑ ω : BondState A, if P (ω i) then Rewire.probability β (XY.freeLaw β Ω) ω else 0) =
      FK.total (start Ω) (stop Ω) (fun _ => β) (fun b => P (b ∘ includeBond h)) := by
  let g (ω : BondState A) : SpinConfiguration 2 → ℝ := if P (ω i) then likelihood (fun _ => β) ω else 0
  have hc (ω) : Continuous (g ω) := by
    unfold g
    split
    · exact continuous_likelihood _ _
    · exact continuous_const
  have hh (ω : BondState A) :
      (if P (ω i) then Rewire.probability β (XY.freeLaw β Ω) ω else 0) =
        ∫ σ, g ω σ ∂(XY.freeLaw β Ω).toMeasure := by
    by_cases he : P (ω i) <;> simp [g, he, Rewire.probability]
  simp_rw [hh]
  rw [← integral_finsetSum _ (fun ω _ =>
    (hc ω).integrable_of_hasCompactSupport (.of_compactSpace _))]
  rw [XY.freeLaw, volumeLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_fill _ _).measurable.aemeasurable
      (continuous_finsetSum _ (fun ω _ => hc ω)).aestronglyMeasurable,
    integral_patternLaw, scale, mul_assoc, FK.total_eq, ← FK.trial_coordinate _ _ _ _ i]
  dsimp only [finiteExpectation]
  rw [mul_div_cancel₀ _ (partition_pos (N := 2) β Ω 0).ne']
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun η => ?_))
  dsimp only
  rw [planarWeight_inner, energy hβ, ← marginal β h, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases he : P (ω i) <;> simp [g, he]

theorem law (hβ : 0 ≤ β) (h : A ⊆ Ω) (i : Fin 2) (P : BondState A → Prop)
    [DecidablePred P] (hc : ∀ ω τ, ω i = τ i → (P ω ↔ P τ)) :
    scale β Ω * (∑ ω, if P ω then Rewire.probability β (XY.freeLaw β Ω) ω else 0) =
      FK.total (start Ω) (stop Ω) (fun _ => β) (fun b => P (Stage.restrictTable h b)) := by
  refine Eq.trans ?_ (coordinate hβ h i (fun b => P (fun _ => b)))
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun ω _ => ?_)
  by_cases hω : P ω
  · rw [ite_eq_left hω, ite_eq_left ((hc ω (fun _ => ω i) rfl).mp hω)]
  · rw [ite_eq_right hω, ite_eq_right (mt (hc ω (fun _ => ω i) rfl).mpr hω)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.End
end
