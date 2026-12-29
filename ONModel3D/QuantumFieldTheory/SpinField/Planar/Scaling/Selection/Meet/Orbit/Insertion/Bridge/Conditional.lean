module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Bridge.Integral

/-! The larger finite observation and the original report have the
same conditional mean on every inner observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Critical MeasureTheory
open Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Separation (Outside history remote)
open scoped Classical Function

variable {A H : Type} {r n j N : ℕ}

theorem integral_over_range {E D : Type} [MeasurableSpace E] [MeasurableSpace D]
    [MeasurableSingletonClass D] [Fintype D]
    {μ : Measure E} {a : E → D} {F : E → ℝ} (ha : Measurable a)
    (hf : Integrable F μ) (s : Set D) :
    (∫ e in a ⁻¹' s, F e ∂μ) =
      ∑ i : s, ∫ e in {e | a e = i.val}, F e ∂μ := by
  let S (i : s) := {e | a e = i.val}
  have hm (i) : MeasurableSet (S i) := ha (measurableSet_singleton i.val)
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj =>
      hij (Subtype.ext ((show _ = i.val from hi).symm.trans hj))
  have he : a ⁻¹' s = ⋃ i, S i := by
    ext e
    exact ⟨fun h => Set.mem_iUnion.mpr ⟨⟨_,h⟩,rfl⟩,fun h => by
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      change a e ∈ s
      exact (show a e = i.val from hi).symm ▸ i.property⟩
  rw [he]
  exact integral_iUnion_fintype hm hd (fun _ => hf.integrableOn)

variable [Fintype A] [Fintype H] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (K : Site → Word H r → Law A) (q : Measure (Site → H)) [IsProbabilityMeasure q]

theorem same_mean (hj : n ≤ j) (hN : j ≤ N)
    {F : (Site → H) × (Site → A) → ℝ} (hf : Integrable F (pair K q))
    (g : Word (Word H r) n → ℝ) (he : ∀ p, F p = g (history r n p.1)) :
    (pair K q)[F | MeasurableSpace.comap (extended r n j N) inferInstance] =ᵐ[pair K q]
      (pair K q)[F | MeasurableSpace.comap (remote r n N) inferInstance] := by
  let μ := pair K q
  let B := remote (H := H) (A := A) r n N
  let D := extended (H := H) (A := A) r n j N
  have hb : Measurable B := Separation.measurable_remote _ _ _
  have hd : Measurable D := extended_measurable _ _ _ _
  have hh : MeasurableSpace.comap B inferInstance ≤ MeasurableSpace.comap D inferInstance := by
    have hD := comap_measurable (m := inferInstance) D
    exact (((measurable_of_finite (extract hj)).comp hD.fst).prodMk hD.snd).comap_le
  let G := μ[F | MeasurableSpace.comap B inferInstance]
  have hG : Integrable G μ := integrable_condExp
  have hm : Measurable[MeasurableSpace.comap B inferInstance] G := stronglyMeasurable_condExp.measurable
  obtain ⟨u,_,hu⟩ := hm.exists_eq_measurable_comp
  refine (ae_eq_condExp_of_forall_setIntegral_eq hd.comap_le hf
    (fun _ _ _ => hG.integrableOn) ?_
    (hm.mono hh le_rfl).stronglyMeasurable.aestronglyMeasurable).symm
  intro S hS _
  obtain ⟨V,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  rw [integral_over_range hd hG,integral_over_range hd hf]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨⟨y,v⟩,_⟩ := z
  have hv : MeasurableSet[MeasurableSpace.comap B inferInstance] {p | B p = (extract hj y,v)} :=
    comap_measurable B (measurableSet_singleton _)
  rw [outer_integral K q hj hN v y hG (fun _ => u (extract hj y,v))
      (fun p hp => by rw [hu,Function.comp_apply]; exact congrArg u hp),
    outer_integral K q hj hN v y hf g (fun p _ => he p)]
  exact congrArg (privateWeight K hN v y * ·) (setIntegral_condExp hb.comap_le hf hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
