module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Cut.Weighted
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! A product comparison for continuous local tests extends one slot at
a time to bounded Borel tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box

open MeasureTheory Finset StatisticalMechanics
open LayerBridge.Exterior (read continuous_read)
open Return.Rank (bounded_weighted_tests)

local notation "Ω" => SpinConfiguration 2

theorem bounded_product_tests {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset Site) (μ : ProbabilityMeasure Ω)
    (ν : ι → ProbabilityMeasure Ω) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ f : ι → Ω → ℝ,
      (∀ i ∈ I, Continuous (f i)) →
      (∀ i ∈ I, ∀ σ, 0 ≤ f i σ) →
      (∀ i ∈ I, DependsOn (f i) (A i : Set Site)) →
      (∫ σ, ∏ i ∈ I, f i σ ∂μ.toMeasure) ≤
        K * ∏ i ∈ I, ∫ σ, f i σ ∂(ν i).toMeasure)
    (f : ι → Ω → ℝ)
    (hm : ∀ i ∈ I, Measurable (f i))
    (hp : ∀ i ∈ I, ∀ σ, 0 ≤ f i σ)
    (hb : ∀ i ∈ I, ∃ M : ℝ, ∀ σ, f i σ ≤ M)
    (hd : ∀ i ∈ I, DependsOn (f i) (A i : Set Site)) :
    (∫ σ, ∏ i ∈ I, f i σ ∂μ.toMeasure) ≤
      K * ∏ i ∈ I, ∫ σ, f i σ ∂(ν i).toMeasure := by
  classical
  have extend (S : Finset ι) (hSI : S ⊆ I) (g : ι → Ω → ℝ)
      (gm : ∀ i ∈ I, Measurable (g i))
      (gp : ∀ i ∈ I, ∀ σ, 0 ≤ g i σ)
      (gb : ∀ i ∈ I, ∃ M : ℝ, ∀ σ, g i σ ≤ M)
      (gd : ∀ i ∈ I, DependsOn (g i) (A i : Set Site))
      (gc : ∀ i ∈ I, i ∉ S → Continuous (g i)) :
      (∫ σ, ∏ i ∈ I, g i σ ∂μ.toMeasure) ≤
        K * ∏ i ∈ I, ∫ σ, g i σ ∂(ν i).toMeasure := by
    induction S using Finset.induction_on generalizing g with
    | empty => exact h g (fun i hi => gc i hi (notMem_empty i)) gp gd
    | insert j S hjS ih =>
      have hj : j ∈ I := hSI (mem_insert_self _ _)
      let E := I.erase j
      let r := read (N := 2) (A j)
      let w (σ : Ω) := ∏ i ∈ E, g i σ
      let D := K * ∏ i ∈ E, ∫ σ, g i σ ∂(ν i).toMeasure
      have memI {i : ι} (hi : i ∈ E) : i ∈ I := (mem_erase.mp hi).2
      have hw : Measurable w := Finset.measurable_fun_prod _ fun i hi => gm i (memI hi)
      have hw₀ (σ : Ω) : 0 ≤ w σ := prod_nonneg fun i hi => gp i (memI hi) σ
      have hwI : Integrable w μ.toMeasure := by
        let M (i : ι) := if hi : i ∈ I then (gb i hi).choose else 0
        refine Integrable.of_bound hw.aestronglyMeasurable (∏ i ∈ E, M i) (.of_forall fun σ => ?_)
        rw [Real.norm_of_nonneg (hw₀ σ)]
        exact prod_le_prod₀ (fun i hi => gp i (memI hi) σ) fun i hi => by
          simpa only [M, dite_eq_left (memI hi)] using (gb i (memI hi)).choose_spec σ
      have hD : 0 ≤ D :=
        mul_nonneg hK (prod_nonneg fun i hi => integral_nonneg (gp i (memI hi)))
      have product (v : ι → Ω → ℝ) (u : Ω → ℝ) (hv : v j = u)
          (he : ∀ i ∈ E, v i = g i) :
          (∏ i ∈ I, v i) = w * u := by
        rw [← prod_erase_mul I v hj, hv, prod_congr rfl he]
        ext σ
        simp [w, Finset.prod_apply]
      have integral_product (v : ι → Ω → ℝ) (u : Ω → ℝ) (hv : v j = u)
          (he : ∀ i ∈ E, v i = g i) :
          K * (∏ i ∈ I, ∫ σ, v i σ ∂(ν i).toMeasure) =
            D * ∫ σ, u σ ∂(ν j).toMeasure := by
        rw [← prod_erase_mul I _ hj, hv, ← mul_assoc]
        exact congrArg (fun q : ℝ => K * q * (∫ σ, u σ ∂(ν j).toMeasure))
          (prod_congr rfl fun i hi => by rw [he i hi])
      have hr : Continuous r := continuous_read (A j)
      have compare (u : Pattern 2 (A j) → ℝ) (hu : Continuous u) (hu₀ : ∀ p, 0 ≤ u p) :
          (∫ σ, w σ * u (r σ) ∂μ.toMeasure) ≤ D * ∫ σ, u (r σ) ∂(ν j).toMeasure := by
        let v := Function.update g j (u ∘ r)
        have vj : v j = u ∘ r := Function.update_self _ _ _
        have vi (i : ι) (hi : i ≠ j) : v i = g i := Function.update_of_ne hi _ _
        have vE (i : ι) (hi : i ∈ E) : v i = g i := vi i (mem_erase.mp hi).1
        have hv : Continuous (u ∘ r) := hu.comp hr
        obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hu.continuousOn
        have vm (i : ι) (hi : i ∈ I) : Measurable (v i) := by
          by_cases e : i = j
          · subst i; rw [vj]; exact hv.measurable
          · rw [vi i e]; exact gm i hi
        have vp (i : ι) (hi : i ∈ I) (σ : Ω) : 0 ≤ v i σ := by
          by_cases e : i = j
          · subst i; rw [vj]; exact hu₀ (r σ)
          · rw [vi i e]; exact gp i hi σ
        have vb (i : ι) (hi : i ∈ I) : ∃ M : ℝ, ∀ σ, v i σ ≤ M := by
          by_cases e : i = j
          · subst i
            rw [vj]
            exact ⟨M, fun σ => hM ⟨r σ, Set.mem_univ _, rfl⟩⟩
          · rw [vi i e]; exact gb i hi
        have vd (i : ι) (hi : i ∈ I) : DependsOn (v i) (A i : Set Site) := by
          by_cases e : i = j
          · subst i
            rw [vj]
            intro σ τ hστ
            exact congrArg u (funext fun x => hστ x x.property)
          · rw [vi i e]; exact gd i hi
        have vc (i : ι) (hi : i ∈ I) (hiS : i ∉ S) : Continuous (v i) := by
          by_cases e : i = j
          · subst i; rw [vj]; exact hv
          · rw [vi i e]; exact gc i hi (by simp [e, hiS])
        have ht := ih ((subset_insert j S).trans hSI) v vm vp vb vd vc
        have hprod (σ : Ω) : (∏ i ∈ I, v i σ) = w σ * u (r σ) := by
          simpa only [Finset.prod_apply, Pi.mul_apply, Function.comp_apply] using
            congrFun (product v (u ∘ r) vj vE) σ
        simp_rw [hprod] at ht
        rwa [integral_product v (u ∘ r) vj vE] at ht
      obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure (sphereLaw 2)
      let q (x : Pattern 2 (A j)) := g j (fillRegion (A j) (fun _ => a) x)
      have hq : Measurable q := (gm j hj).comp (continuous_fill _ _).measurable
      have hqG (σ : Ω) : q (r σ) = g j σ :=
        gd j hj (fun x hx => by
          have hx' : x ∈ A j := hx
          rw [fillRegion, dite_eq_left hx']
          rfl)
      obtain ⟨M, hM⟩ := gb j hj
      have hMeas := bounded_weighted_tests hr.measurable hw hwI hw₀ hD compare
        hq (fun _ => gp j hj _) (fun _ => hM _)
      simp_rw [hqG] at hMeas
      have hprod (σ : Ω) : (∏ i ∈ I, g i σ) = w σ * g j σ :=
        prod_erase_mul I (fun i => g i σ) hj |>.symm
      simp_rw [hprod]
      rw [integral_product g (g j) rfl (fun _ _ => rfl)]
      exact hMeas
  exact extend I Subset.rfl f hm hp hb hd (fun _ hi hn => (hn hi).elim)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box
