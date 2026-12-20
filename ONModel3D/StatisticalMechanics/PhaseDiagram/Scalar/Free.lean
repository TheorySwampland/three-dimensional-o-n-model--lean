module

public import ONModel3D.StatisticalMechanics.Ising.Free
import NonzeroQFT.FreeTupleMoment
import NonzeroQFT.SelectionGibbs
import all UniqueCFT.Lattice.PlaneTranslation
import Mathlib.MeasureTheory.Constructions.Projective

/-! The scalar free state at nonnegative inverse temperature. The
translated-box comparison for arbitrary finite spin products gives
stationarity, as in continuity/scalar-phase §1.3 and §6. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory
open QFTModel.ONModel3D.Ising (spinEquiv)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (boxTupleMoment_shift_le add_mem_box_of_mem latticeRadius)
open scoped Topology

variable {β : ℝ}

def free (β : ℝ) : ProbabilityMeasure (SpinConfiguration 1) :=
  (Ising.exists_unique_free_one (le_max_right β 0)).exists.choose

theorem free_spec (hb : 0 ≤ β) : IsFreeBoundaryState β (free β) := by
  have h := (Ising.exists_unique_free_one (le_max_right β 0)).exists.choose_spec
  change IsFreeBoundaryState (max β 0) (free β) at h
  rwa [max_eq_left hb] at h

theorem free_gibbs (hb : 0 ≤ β) : IsGibbsState β (free β) :=
  free_isGibbs (free_spec hb)

theorem tendsto_free (hb : 0 ≤ β) :
    Tendsto (fun r => volumeLaw β (box r) 0 (fun _ => spinEquiv true)) atTop (𝓝 (free β)) :=
  (isFreeBoundaryState_iff_tendsto β (free β) (fun _ _ => spinEquiv true)).mp (free_spec hb)

private theorem translated_product {ν : ProbabilityMeasure (Site → Bool)}
    (hb : 0 ≤ β) (hν : ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState β ν)
    {α : Type} (z : α → Site) (s : Finset α) (a : Site) :
    (∫ σ, ∏ i ∈ s, Ising3D.spinValue σ (z i + a) ∂ν.toMeasure) =
      ∫ σ, ∏ i ∈ s, Ising3D.spinValue σ (z i) ∂ν.toMeasure := by
  classical
  let e := (Fintype.equivFin ↥s).symm
  have he (f : α → ℝ) : (∏ i, f (e i)) = ∏ i ∈ s, f i :=
    (e.prod_comp (fun i => f i.val)).trans (Finset.prod_coe_sort s f)
  have hle (w : α → Site) (d : Site) :
      (∫ σ, ∏ i ∈ s, Ising3D.spinValue σ (w i) ∂ν.toMeasure) ≤
        ∫ σ, ∏ i ∈ s, Ising3D.spinValue σ (w i + d) ∂ν.toMeasure := by
    simp_rw [← he]
    have ht := (hν.tendsto_boxTupleMoment (fun i => w (e i) + d)).comp
      (tendsto_add_atTop_nat (latticeRadius d))
    refine le_of_tendsto_of_tendsto (hν.tendsto_boxTupleMoment (fun i => w (e i))) ht ?_
    filter_upwards [eventually_subset_box (s.image w)] with r hr
    exact boxTupleMoment_shift_le hb d (fun _ hx => add_mem_box_of_mem hx d)
      (fun i => w (e i)) (fun i => hr (Finset.mem_image_of_mem _ (e i).property))
  exact le_antisymm (by simpa only [add_neg_cancel_right] using hle (fun i => z i + a) (-a))
    (hle z a)

private theorem boolean_stationary {ν : ProbabilityMeasure (Site → Bool)}
    (hb : 0 ≤ β) (hν : ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState β ν) :
    Ising3D.StatisticalMechanics.IsTranslationInvariant ν := by
  intro a
  let T (σ : Site → Bool) (x : Site) := σ (a+x)
  have ht : Measurable T := Measurable.of_eval fun _ => measurable_pi_apply _
  let P (I : Finset Site) := ν.toMeasure.map (fun σ i => σ (i : ↥I).val)
  have hp : IsProjectiveLimit (α := fun _ : Site => Bool) ν.toMeasure P := fun _ => rfl
  refine ⟨ht, IsProjectiveLimit.unique ?_ hp⟩
  intro I
  have hm : Measurable (I.restrict (π := fun _ => Bool)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  change (ν.toMeasure.map T).map (I.restrict (π := fun _ => Bool)) =
    ν.toMeasure.map (I.restrict (π := fun _ => Bool))
  rw [Measure.map_map hm ht]
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (hm.comp ht) (measurableSet_singleton _),
    Measure.map_apply hm (measurableSet_singleton _)]
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ν.toMeasure.real {σ | (fun i : ↥I => σ (a + i.val)) = y} =
    ν.toMeasure.real {σ | (fun i : ↥I => σ i.val) = y}
  -- The finite cylinder expansion applies to any Boolean law.
  rw [UniqueCFT.cylinder_expansion ν (fun i : ↥I => a + i.val) y,
    UniqueCFT.cylinder_expansion ν (fun i : ↥I => i.val) y]
  simp only [add_comm a, translated_product hb hν (fun i : ↥I => i.val) _ a]

theorem free_stationary (hb : 0 ≤ β) : IsTranslationInvariant (free β) :=
  (Ising.translationInvariant_iff_boolean _).mpr
    (boolean_stationary hb (Ising.boolean_of_free (free_spec hb)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
end
