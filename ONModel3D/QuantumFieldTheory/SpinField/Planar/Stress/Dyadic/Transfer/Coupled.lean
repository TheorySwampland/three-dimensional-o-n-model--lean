module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Omit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Bounded

/-! The error of the full signed table change.
A common Gaussian draw is used for both tables. This permits
cancellation even when a long tuple lies entirely near the outside
edge of the enlarged table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Root.Trim

variable {I K : Type} [Fintype I] [Fintype K] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table K} {e : K ↪ I} {M L E F G : ℝ}

def observedError (T : Grid.Table I) (ν : Grid.Law) (M : ℝ) (p : Part) (z : Sample I) : ℝ :=
  errorAt T ν M p (observed T z)

theorem bounded_table (ν : Grid.Law)
    (hS : ∀ u, IsBoundedObservable (T.signal u))
    (hV : ∀ i b j, IsBoundedObservable (T.velocity i b j)) :
    IntegrableTable ν T :=
  fun n i b => (Posterior.memLp_sampleMixed_bounded ν hS hV n i b).integrable (by norm_num)

theorem observedError_integrable (ν : Grid.Law) (M : ℝ) (p : Part)
    (hS : ∀ u, IsBoundedObservable (T.signal u))
    (hV : ∀ i b j, IsBoundedObservable (T.velocity i b j)) :
    Integrable (observedError T ν M p) (ν.toMeasure.prod (Grid.noise I)) := by
  let J := affineJet (polarization p)
  let g := fun z : Sample I => ∑ j, Grid.strain ν M p {T with root := j} (observed T z)
  let f := fun z : Sample I => (observedTable T ν z).positionSum J
  have hg : Integrable g (ν.toMeasure.prod (Grid.noise I)) := by
    apply integrable_finsetSum
    intro i _
    have hi : IntegrableTable ν {T with root := i} := bounded_table ν hS hV
    exact hi.strain M p
  have hf : Integrable f (ν.toMeasure.prod (Grid.noise I)) := by
    let v := fun i b => value (globalProbe (T.pos i) b) (J (T.pos i))
    change Integrable (fun z => ∑ i, ∑ b,
      v i b * Posterior.sampledScore ν T.signal T.velocity i b z) (ν.toMeasure.prod (Grid.noise I))
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun b _ => ?_
    exact (Posterior.sampledScore_zero (fun u => (hS u).1) (fun i b j => (hV i b j).1)
      (fun j => (hV i b j).integrable ν)).1.const_mul _
  exact (hg.sub hf).congr (.of_forall fun z => grid_identity T ν (observed T z) M p)

/-- First moment of the signed chain error of the insertion. -/
abbrev ChangeBound (T : Grid.Table I) (U : Grid.Table K) (e : K ↪ I)
    (ν : Grid.Law) (M : ℝ) (p : Part) (E : ℝ) : Prop :=
  MeanAbs (ν.toMeasure.prod (Grid.noise I))
    (fun z => observedError T ν M p z - observedError U ν M p (restrict e z)) E

theorem ChangeBound.of_motion (p : Part) (hy : ∀ j, U.pos j = T.pos (e j))
    (hS : ∀ u, IsBoundedObservable (T.signal u))
    (hV : ∀ i b j, IsBoundedObservable (T.velocity i b j))
    (hT : ∀ u, IsBoundedObservable (U.signal u))
    (hW : ∀ i b j, IsBoundedObservable (U.velocity i b j))
    (ht : MotionBound T ν p E) (hu : MotionBound U ν p F)
    (hL : 1 ≤ L) (hpos : ∀ i, ‖T.pos i‖ ≤ L) (hG : 0 ≤ G)
    (h₂ : LongChange T U e ν M 2 G) (h₃ : LongChange T U e ν M 3 G) :
    ChangeBound T U e ν M p
      (E + F + 4096 * L ^ 3 * ((tupleCount I 2 + tupleCount I 3) * G)) := by
  have hd := defect_change (bounded_table ν hS hV) (bounded_table ν hT hW)
    hy p hL hpos hG h₂ h₃
  have hp := preserving_restrict ν e
  obtain ⟨g, hg, hb, hE⟩ := ht
  obtain ⟨f, hf, hc, hF⟩ := hu
  have hk := hp.integrable_comp_of_integrable hf
  have hi : Integrable (fun z => observedError T ν M p z - observedError U ν M p (restrict e z)) (ν.toMeasure.prod (Grid.noise I)) :=
    (observedError_integrable ν M p hS hV).sub
      (hp.integrable_comp_of_integrable (observedError_integrable ν M p hT hW))
  refine ⟨hi, (integral_mono_ae hi.abs ((hg.add hk).add hd.integrable.abs) ?_).trans ?_⟩
  · have h' : ∀ᵐ z ∂ν.toMeasure.prod (Grid.noise I),
        |observedError T ν M p z - observedError U ν M p (restrict e z)| ≤
          g z + f (restrict e z) +
          |defect T ν (observed T z) M (affineJet (polarization p)) (affineFlux (polarization p)) -
           defect U ν (observed U (restrict e z)) M (affineJet (polarization p))
             (affineFlux (polarization p))| := by
      filter_upwards [hb, hp.quasiMeasurePreserving.ae hc] with w h₁ h₂
      simp only [observedError, errorAt]
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans
        (add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) le_rfl)
    exact h'
  have hm := integral_map hp.aemeasurable (f := f) (by
    rw [hp.map_eq]
    exact hf.aestronglyMeasurable)
  rw [hp.map_eq] at hm
  rw [integral_add' (hg.add hk) hd.integrable.abs, integral_add' hg hk]
  exact add_le_add (add_le_add hE (hm.symm.trans_le hF)) hd.bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
