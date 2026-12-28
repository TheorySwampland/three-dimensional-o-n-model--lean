module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight.Kernel

/-! A wall test is split according to the four possible missing signs.
The remainder is the true simultaneous four-sign crossing probability in
the sampled graph, without any independence assumption on the colours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire

open Collision MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Exclusion.Delete.Bond
open Exclusion.Delete.Single (Absent portion continuous_portion mem_contacts)
open Exclusion.Colour (Leg)
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Construction (cubeWall)
open scoped Classical

variable {A U V : Finset Site} {J : LatticeBond → ℝ}
  {s : ℕ} {ν π : State} {D : ℝ}

/-- The sign is recorded at the rim facing the altered bonds. -/
def miss (A U V : Finset Site) (k : Leg) : Set Sample :=
  {ω | Absent (restrict A ω) k U V ω.1}

def four (A U V : Finset Site) : Set Sample := (⋃ k, miss A U V k)ᶜ

theorem mem_four {ω : Sample} :
    ω ∈ four A U V ↔ ∀ k : Leg, ∃ x ∈ U, signed k x ω.1 ∧
      ∃ y ∈ V, labels A ω k.1 x = labels A ω k.1 y := by
  simp only [four, Set.mem_compl_iff, Set.mem_iUnion, miss, Set.mem_ofPred_eq, Absent,
    mem_contacts, label_eq]
  push Not
  exact forall_congr' fun k => ⟨fun ⟨x, ⟨hx, hy⟩, hz⟩ => ⟨x, hx, hz, hy⟩,
    fun ⟨x, hx, hz, hy⟩ => ⟨x, ⟨hx, hy⟩, hz⟩⟩

theorem measurable_miss (A U V : Finset Site) (k : Leg) :
    MeasurableSet (miss A U V k) := by
  have he : miss A U V k =
      ⋂ x : Site, ({ω | x ∈ Exclusion.Delete.Single.contacts (restrict A ω) k.1 U V} ∩
        {ω : Sample | signed k x ω.1})ᶜ := by
    ext ω
    simp only [miss, Set.mem_ofPred_eq, Absent, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff,
      not_and]
  rw [he]
  refine MeasurableSet.iInter fun x => MeasurableSet.compl (MeasurableSet.inter ?_
    (measurable_signed k x))
  let S := {w : BondState A | x ∈ Exclusion.Delete.Single.contacts w k.1 U V}
  exact measurable_restrict A (Set.to_countable S).measurableSet

theorem measurable_four (A U V : Finset Site) : MeasurableSet (four A U V) :=
  (MeasurableSet.iUnion (measurable_miss A U V)).compl

theorem chance_eq (hJ : 0 ≤ J) (A U V : Finset Site) (k : Leg) (σ : SpinConfiguration 2) :
    chance J (miss A U V k) σ = ∑ w : BondState A, portion J w k U V σ := by
  let S := Finset.univ.filter fun w : BondState A => Absent w k U V σ
  let F (w : BondState A) := restrict A ⁻¹' {w}
  have hd : Set.PairwiseDisjoint (↑S) F := by
    intro u _ v _ hu
    exact Set.disjoint_left.mpr fun ω h h' => hu
      ((show restrict A ω = u from h).symm.trans (show restrict A ω = v from h'))
  have hm (w : BondState A) (_ : w ∈ S) : MeasurableSet (F w) :=
    measurable_restrict A (measurableSet_singleton _)
  have he : miss A U V k =ᵐ[kernel J σ] ⋃ w ∈ S, F w := by
    filter_upwards [keeps J σ] with ω hω
    simp [miss, F, S, hω]
  change (kernel J σ).real _ = _
  rw [measureReal_congr he, measureReal_biUnion_finset hd hm]
  unfold S
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (if Absent w k U V σ then (kernel J σ).real (restrict A ⁻¹' {w}) else 0) = _
  rw [cylinder hJ]
  rfl

theorem continuous_chance (hJ : 0 ≤ J) (hd : Disjoint U V) (A : Finset Site) (k : Leg) :
    Continuous (chance J (miss A U V k)) := by
  rw [show chance J (miss A U V k) = _ from funext (chance_eq hJ A U V k)]
  exact continuous_finsetSum _ fun _ _ => continuous_portion hd hJ _ _

theorem total (J : LatticeBond → ℝ) (A U V : Finset Site) (σ : SpinConfiguration 2) :
    1 ≤ ∑ k, chance J (miss A U V k) σ + chance J (four A U V) σ := by
  let E := ⋃ k, miss A U V k
  have he := measureReal_add_measureReal_compl (μ := kernel J σ)
    (show MeasurableSet E from MeasurableSet.iUnion (measurable_miss A U V))
  rw [probReal_univ] at he
  exact he.ge.trans (add_le_add (measureReal_iUnion_fintype_le _) le_rfl)

/-- The same table is compared separately for each missing sign. -/
theorem loss (hJ : 0 ≤ J) (hd : Disjoint U V) (hD : 0 ≤ D)
    (hc : ∀ F : Observable, DependsOn F (cubeWall s : Set Site) → (∀ σ, 0 ≤ F σ) →
      ∀ k : Leg, (∫ σ, F σ * chance J (miss A U V k) σ ∂ν.toMeasure) ≤
        D * ∫ σ, F σ * chance J (miss A U V k) σ ∂π.toMeasure) :
    Delete.Loss s ν π (4*D) ((Exclusion.Delete.Bond.law J ν).toMeasure.real (four A U V)) := by
  intro B hB F hf hp hb
  let G (k : Leg) (σ : SpinConfiguration 2) := F σ * chance J (miss A U V k) σ
  have hi (k : Leg) (_ : k ∈ Finset.univ) : Integrable (G k) ν.toMeasure :=
    (F.continuous.mul (continuous_chance hJ hd A k)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj : Integrable (chance J (four A U V)) ν.toMeasure := by
    refine (integrable_const (μ := ν.toMeasure) (1:ℝ)).mono'
      (chance_measurable J (measurable_four _ _ _)).aestronglyMeasurable (.of_forall fun σ => ?_)
    rw [Real.norm_of_nonneg (chance_nonneg _ _ _)]
    exact chance_le _ _ _
  have hu (σ) : F σ ≤ ∑ k, G k σ + B * chance J (four A U V) σ := by
    refine le_trans (le_mul_of_one_le_right (hp σ) (total J A U V σ)) ?_
    rw [mul_add, Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hb σ) (chance_nonneg ..))
  have hv := integral_mono (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((integrable_finsetSum _ hi).add (hj.const_mul B)) hu
  rw [integral_add' (integrable_finsetSum _ hi) (hj.const_mul B), integral_finsetSum _ hi,
    integral_const_mul] at hv
  rw [event_probability J ν (measurable_four _ _ _)]
  refine hv.trans (add_le_add ?_ le_rfl)
  have he (k : Leg) : (∫ σ, G k σ ∂ν.toMeasure) ≤ D * ∫ σ, F σ ∂π.toMeasure := by
    refine (hc F hf hp k).trans (mul_le_mul_of_nonneg_left ?_ hD)
    exact integral_mono
      ((F.continuous.mul (continuous_chance hJ hd A k)).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun σ => mul_le_of_le_one_right (hp σ) (chance_le ..))
  refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => he k)).trans_eq ?_
  simp [Exclusion.Colour.Leg, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire
end
