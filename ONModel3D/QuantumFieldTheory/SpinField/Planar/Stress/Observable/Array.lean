module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ArrayMass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ArraySixth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ArrayPrediction

/-!
# Restoring internal and cubic symmetry on a displacement array

The same projected array realizes both sums. Its first moments retain
a uniform sixth-norm estimate, with the same group constant as for its
mass and its prediction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian

variable {ν : Grid.Law} {r : ℕ} {W : Site → Observable} {H : ℝ}

theorem RawArrayBound.project (h : RawArrayBound ν r W H) (hν : IsFreeBoundaryState betaChi ν)
    (p : Part) : ArrayBound ν r (projectArray p W) (projectCost p * H) := by
  refine ⟨mul_nonneg (projectCost_pos p).le h.nonneg, ?_, ?_, ?_, ?_,
    fun _ hu => (projectArray_bounded p h.bounded hu).integrable _,
    h.project_mass p, fun i => (h.project_first p i).1, fun i => (h.project_first p i).2⟩
  · intro u hu
    have hb := projectArray_bounded p h.bounded hu
    obtain ⟨C, hC⟩ := hb.2
    exact ⟨hb.1, MemLp.of_bound hb.1.aestronglyMeasurable C
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hC _)),
      projectArray_support p (fun v hv => (h.localize v hv).dependsOn) hu⟩
  · intro u hu O σ τ he
    refine Finset.sum_congr rfl fun g _ => congrArg (cellWeight p g * ·) ?_
    have eq : τ ∘ permuteCell g = rotateConfig O (σ ∘ permuteCell g) :=
      funext fun _ => Subtype.ext (he _)
    rw [eq, internalAverage_rotate]
  · intro u hu
    have hm : Grid.Input ν r ν := .inl rfl
    unfold projectArray
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun g _ => ?_
      have hv := permuteCell_back_mem g hu
      have he := (integral_signedPermutation (hm.cubic hν) g.1 g.2
        (h.bounded _ hv).internalAverage.1).trans
        ((hm.average hν (h.bounded _ hv) (h.localize _ hv).dependsOn).trans (h.centered _ hv))
      rw [integral_const_mul]
      exact mul_eq_zero_of_right _ he
    · exact fun g _ => (((h.bounded _ (permuteCell_back_mem g hu)).internalAverage.reindex
        (permuteCell g)).integrable _).const_mul _
  · intro u hu σ
    refine Finset.sum_congr rfl fun g _ => congrArg (cellWeight p g * ·) ?_
    rw [permuteCell_back_neg]
    apply integral_congr_ae
    filter_upwards with a
    have he : rotateConfig (spinAction a) ((σ ∘ Neg.neg) ∘ permuteCell g) =
        rotateConfig (spinAction a) (σ ∘ permuteCell g) ∘ Neg.neg := by
      funext v
      change rotatePoint _ (σ (-(permuteCell g v))) = rotatePoint _ (σ (permuteCell g (-v)))
      rw [permuteCell_neg]
    rw [he, h.flip _ (permuteCell_back_mem g hu)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
