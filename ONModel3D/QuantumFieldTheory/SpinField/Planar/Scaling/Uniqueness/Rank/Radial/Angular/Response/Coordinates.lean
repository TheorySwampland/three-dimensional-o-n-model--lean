module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Disjoint.Pair

/-! Distinct coordinate labels give distinct points almost everywhere.
Concatenation of two independent finite words preserves the full
product measure, including the vacuum words of length zero. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response


open MeasureTheory Filter
open QFTInfra.Foundation
open scoped Topology


theorem almost_distinct (μ : Measure (Point 2)) [IsFiniteMeasure μ] [NoAtoms μ]
    (I : Type) [Fintype I] :
    ∀ᵐ z ∂Measure.pi (fun _ : I => μ), Function.Injective z := by
  classical
  have hz (x : Point 2) : μ {x} = 0 := by
    by_contra hn
    obtain ⟨T,hT,_,ht,hl⟩ := (noAtoms_iff_forall_exists.mp
      (inferInstance : NoAtoms μ)) {x} (measurableSet_singleton x) (pos_of_ne_zero hn)
    obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero ht.ne'
    exact hl.not_ge (measure_mono (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp
      (hT hy)) ▸ hy)))
  have ha : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
    refine (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).mpr ?_
    refine .of_forall fun x => ?_
    rw [ae_iff]
    refine measure_mono_null ?_ (hz x)
    exact fun _ h => (not_not.mp h).symm
  have he (i j : I) : ∀ᵐ z ∂Measure.pi (fun _ : I => μ), z i = z j → i = j := by
    by_cases h : i = j
    · exact .of_forall fun _ _ => h
    have hm := Coordinates.split_preserving μ h
    have ht : ∀ᵐ p ∂(μ.prod μ).prod (Measure.pi fun _ : Coordinates.Others h => μ),
        p.1.1 ≠ p.1.2 :=
      Measure.quasiMeasurePreserving_fst.ae ha
    filter_upwards [hm.quasiMeasurePreserving.ae ht] with z hz
    rw [Coordinates.split_pair] at hz
    exact fun h' => (hz h').elim
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => he i j

theorem append (μ : Measure (Point 2)) [IsFiniteMeasure μ] (n m : ℕ) :
    MeasurePreserving (fun p : Config 2 n × Config 2 m => Fin.append p.1 p.2)
      ((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin m => μ)))
      (Measure.pi fun _ : Fin (n+m) => μ) := by
  have ha := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin m => μ)
  have hb := measurePreserving_piCongrLeft (fun _ : Fin (n+m) => μ) finSumFinEquiv
  convert (hb.comp ha) using 1
  funext p i
  obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective i
  change Fin.append p.1 p.2 (finSumFinEquiv k) =
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+m) => Point 2) finSumFinEquiv)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => Point 2)).symm p)
      (finSumFinEquiv k)
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases k with
  | inl i => rw [finSumFinEquiv_apply_left,Fin.append_left]; rfl
  | inr i => rw [finSumFinEquiv_apply_right,Fin.append_right]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
