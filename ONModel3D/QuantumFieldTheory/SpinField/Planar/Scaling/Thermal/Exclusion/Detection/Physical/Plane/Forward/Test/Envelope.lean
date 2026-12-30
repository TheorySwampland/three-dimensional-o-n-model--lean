module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Refresh

/-! A common envelope for all inner scores. Under exterior
domination its high values cost little even after the insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum rim)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open scoped Classical Topology

variable {I : Finset Site} {X Y : Reading} {P : Pair}

theorem refresh_factor (hx : Valid X) (hy : Valid Y)
    (hd : DependsOn X (I : Set Site)ᶜ) (σ : Patch.Spin) :
    refresh I (fun τ => X τ * Y τ) σ = X σ * refresh I Y σ := by
  have he (η : Pattern 2 I) : X (fillRegion I σ η) = X σ := by
    refine hd fun x h => ?_
    rw [fillRegion,dite_eq_right (show x ∉ I from h)]
  simp only [refresh,updateLaw,volumeLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill I σ).measurable.aemeasurable (hx.mul hy).1.aestronglyMeasurable,
    integral_map (continuous_fill I σ).measurable.aemeasurable hy.1.aestronglyMeasurable,he,
    integral_const_mul]

theorem refresh_pair (hx : Valid X) (hy : Valid Y) (hd : DependsOn X (I : Set Site)ᶜ) :
    (∫ σ, X σ * refresh I Y σ ∂vacuum) = ∫ σ, X σ * Y σ ∂vacuum := by
  simp_rw [← refresh_factor hx hy hd]
  exact (integral_update_of_gibbs (XY.freeState_gibbs betaChi) I ((hx.mul hy).int vacuum)).symm

theorem refresh_product (I : Finset Site) (hx : Valid X) (hy : Valid Y) (σ : Patch.Spin) :
    refresh I (fun τ => X τ * Y τ) σ ≤ refresh I X σ :=
  integral_mono ((hx.mul hy).int _) (hx.int _)
    fun τ => mul_le_of_le_one_right (hx.2 τ).1 (hy.2 τ).2

theorem refresh_rim (hx : Valid X) (hd : DependsOn X (I : Set Site)) :
    DependsOn (refresh I X) (rim I : Set Site) :=
  (refresh_scope I hx hd).mono (Set.union_subset
    (show (I : Set Site) \ (I : Set Site) ⊆ (rim I : Set Site) by simp) Set.Subset.rfl)

theorem refresh_law (hm : 0 < ((fieldMeasure P).mass : ℝ)) (hx : Valid X)
    (hd : DependsOn X (I : Set Site)ᶜ) :
    (∫ σ, X σ ∂(normalizedLaw (fieldMeasure P)).toMeasure) =
      sourceScale P * ∫ σ, refresh I (unitSource P) σ * X σ ∂vacuum := by
  rw [normalized_source hm]
  simp_rw [mul_comm _ (X _)]
  exact congrArg (sourceScale P * ·) (refresh_pair hx (unit_valid _) hd).symm

theorem refresh_rare (I : Finset Site) (hm : 0 < ((fieldMeasure P).mass : ℝ)) (M : ℝ) :
    M * (∫ σ, above M (sourceScale P) (refresh I (unitSource P)) σ ∂vacuum) ≤ 1 := by
  let V := refresh I (unitSource P)
  have hv := refresh_valid I (unit_valid P)
  have hc : 0 < sourceScale P := by unfold sourceScale; positivity
  have hu := refresh_law (I := I) (X := 1) hm
    ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩ (fun _ _ _ => rfl)
  simp only [Pi.one_apply,mul_one,integral_const,probReal_univ,one_smul] at hu
  refine le_trans ?_ hu.symm.le
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono (((above_valid M _ hv).int vacuum).const_mul M)
    ((hv.int vacuum).const_mul _) fun σ => ?_
  change M * above M (sourceScale P) V σ ≤ sourceScale P * V σ
  by_cases hs : M < sourceScale P * V σ
  · simp [above,Set.indicator,hs,hs.le]
  simpa [above,Set.indicator,hs] using mul_nonneg hc.le (hv.2 σ).1

theorem refresh_tail {ι : Type*} {l : Filter ι} {P : ι → Pair} {I : ι → Finset Site}
    {A : ι → Set Site} (hm : ∀ᶠ i in l, 0 < ((fieldMeasure (P i)).mass : ℝ))
    (hs : ∀ᶠ i in l, DependsOn (unitSource (P i)) (I i : Set Site) ∧
      (rim (I i) : Set Site) ⊆ A i)
    (hd : Dominates l A (fun _ => vacuum)
      (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > (0:ℝ), ∀ᶠ i in l,
      let v := refresh (I i) (unitSource (P i))
      let c := sourceScale (P i)
      c * (∫ σ, v σ * above M c v σ ∂vacuum) < ε := by
  obtain ⟨δ,hδ,he⟩ := hd _ hε
  let M := 2/δ
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,hM,?_⟩
  filter_upwards [hm,hs,he] with i hi hu ht
  have hv := refresh_valid (I i) (unit_valid (P i))
  have hz := above_valid M (sourceScale (P i)) hv
  have hr := above_on M (sourceScale (P i)) (refresh_rim (unit_valid _) hu.1)
  have hy : (rim (I i) : Set Site) ⊆ (I i : Set Site)ᶜ := fun _ h => (Finset.mem_sdiff.mp h).2
  refine (refresh_law hi hz (hr.mono hy)).symm.trans_lt (ht _ hz (hr.mono hu.2)
    ((mul_lt_mul_iff_right₀ hM).mp ?_))
  exact (refresh_rare _ hi M).trans_lt (by rw [show M * δ = 2 from div_mul_cancel₀ _ hδ.ne']; norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
