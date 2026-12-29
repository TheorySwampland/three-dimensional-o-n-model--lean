module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Bridge.Weight

/-! Set integrals over the extended word factor without inverting
the mass of any atom, including atoms of zero probability. -/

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

theorem integral_slices {E D I : Type} [MeasurableSpace E] [MeasurableSpace D]
    [MeasurableSingletonClass D] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {μ : Measure E} {a : E → I} {b : E → D} {F : E → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hf : Integrable F μ) (d : D) (c : I → ℝ)
    (hc : ∀ e, b e = d → F e = c (a e)) :
    (∫ e in {e | b e = d}, F e ∂μ) =
      ∑ i, μ.real {e | a e = i ∧ b e = d} * c i := by
  let S (i : I) := {e | a e = i ∧ b e = d}
  have hm (i) : MeasurableSet (S i) :=
    (ha (measurableSet_singleton i)).inter (hb (measurableSet_singleton d))
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.1.symm.trans hj.1)
  have he : {e | b e = d} = ⋃ i, S i := by
    ext e
    exact ⟨fun h => Set.mem_iUnion.mpr ⟨_,rfl,h⟩,fun h => (Set.mem_iUnion.mp h).choose_spec.2⟩
  rw [he,integral_iUnion_fintype hm hd (fun _ => hf.integrableOn)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_fun (f := F) (g := fun _ => c i) (hm i)
    (fun e he => (hc e he.2).trans (congrArg c he.1)),setIntegral_const,smul_eq_mul]

variable [Fintype A] [Fintype H] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (K : Site → Word H r → Law A) (q : Measure (Site → H)) [IsProbabilityMeasure q]

theorem outer_integral (hj : n ≤ j) (hN : j ≤ N)
    (v : Outside (Word H r) n N) (y : Word A j) {F : (Site → H) × (Site → A) → ℝ}
    (hf : Integrable F (pair K q)) (c : Word (Word H r) n → ℝ)
    (hc : ∀ p, remote r n N p = (extract hj y,v) → F p = c (history r n p.1)) :
    (∫ p in {p | extended r n j N p = (y,v)}, F p ∂pair K q) =
      privateWeight K hN v y *
        ∫ p in {p | remote r n N p = (extract hj y,v)}, F p ∂pair K q := by
  have ha : Measurable (fun p : (Site → H) × (Site → A) => history r n p.1) :=
    (Separation.measurable_history r n).comp measurable_fst
  have he (p : (Site → H) × (Site → A)) (hp : extended r n j N p = (y,v)) :
      remote r n N p = (extract hj y,v) :=
    congrArg (fun z => (extract hj z.1,z.2)) hp
  rw [integral_slices ha (extended_measurable r n j N) hf (y,v) c (fun p hp => hc p (he p hp)),
    integral_slices ha (Separation.measurable_remote r n N) hf _ c hc,Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by
    rw [outer_mass K q hj hN,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
