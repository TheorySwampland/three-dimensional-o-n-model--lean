module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Cut.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Cut.Weighted
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! Bounded Borel segment losses obey the same cut comparison.
Weighted marginal order extends one continuous test at a time. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Filter Finset StatisticalMechanics
open LayerBridge.Exterior (read continuous_read)
local notation "Ω" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

theorem measurable_product :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℕ}, 1 ≤ t → ∀ (o : Site) (n : ℕ) {V : Finset Site},
      (∀ i ∈ range n, collar o (scale t i) ⊆ V) →
      ∀ f : ℕ → Ω → ℝ,
        (∀ i ∈ range n, Measurable (f i)) →
        (∀ i ∈ range n, ∀ σ, 0 ≤ f i σ) →
        (∀ i ∈ range n, ∃ M : ℝ, ∀ σ, f i σ ≤ M) →
        (∀ i ∈ range n, DependsOn (f i) (zone o (scale t i) : Set Site)) →
      (∫ σ, ∏ i ∈ range n, f i σ ∂(free V).toMeasure) ≤
        C^n * ∏ i ∈ range n, (∫ σ, f i σ ∂(free (collar o (scale t i))).toMeasure) := by
  obtain ⟨C,hC,hcont⟩ := continuous_product
  refine ⟨C,hC,fun {t} ht o n {V} hV f hm hp hb hd => ?_⟩
  classical
  let μ := (free V).toMeasure
  let ν (i : ℕ) := (free (collar o (scale t i))).toMeasure
  have hs : ∀ S : Finset ℕ, S ⊆ range n →
      ∀ f' : ℕ → Ω → ℝ,
        (∀ i ∈ range n, Measurable (f' i)) →
        (∀ i ∈ range n, ∀ σ, 0 ≤ f' i σ) →
        (∀ i ∈ range n, ∃ M : ℝ, ∀ σ, f' i σ ≤ M) →
        (∀ i ∈ range n, DependsOn (f' i) (zone o (scale t i) : Set Site)) →
        (∀ i ∈ range n, i ∉ S → Continuous (f' i)) →
      (∫ σ, ∏ i ∈ range n, f' i σ ∂μ) ≤ C^n * ∏ i ∈ range n, ∫ σ, f' i σ ∂ν i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ g _ hg _ hgd hgc
      exact hcont ht o n hV g (fun j hj => hgc j hj (notMem_empty j)) hg hgd
    | insert j S hjs ih =>
      intro hsub g gm gp gb gd gc
      have hj : j ∈ range n := hsub (mem_insert_self ..)
      have hS : S ⊆ range n := (subset_insert j S).trans hsub
      let E := (range n).erase j
      let A := zone o (scale t j)
      let r := read (N := 2) A
      have hr : Continuous r := continuous_read A
      let w (σ : Ω) := ∏ i ∈ E, g i σ
      let D := C^n * ∏ i ∈ E, ∫ σ, g i σ ∂ν i
      have he (i : ℕ) (hi : i ∈ E) := (mem_erase.mp hi).2
      have hw : Measurable w := Finset.measurable_fun_prod _ fun i hi => gm i (he i hi)
      have hw₀ (σ : Ω) : 0 ≤ w σ := prod_nonneg fun i hi => gp i (he i hi) σ
      have hwI : Integrable w μ := by
        let M (i : ℕ) := if hi : i ∈ range n then (gb i hi).choose else 0
        have hMi (i : ℕ) (hi : i ∈ E) (σ : Ω) : g i σ ≤ M i := by
          simp only [M,dite_eq_left (he i hi)]
          exact (gb i (he i hi)).choose_spec σ
        refine Integrable.of_bound hw.aestronglyMeasurable (∏ i ∈ E, M i) (.of_forall fun σ => ?_)
        rw [Real.norm_of_nonneg (hw₀ σ)]
        exact prod_le_prod₀ (fun i hi => gp i (he i hi) σ) (fun i hi => hMi i hi σ)
      have hD : 0 ≤ D :=
        mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (prod_nonneg fun i hi => integral_nonneg (gp i (he i hi)))
      have hCut (u : Pattern 2 A → ℝ) (hu : Continuous u) (hu₀ : ∀ p, 0 ≤ u p) :
          (∫ σ, w σ * u (r σ) ∂μ) ≤ D * ∫ σ, u (r σ) ∂ν j := by
        let b (i : ℕ) (σ : Ω) := if i = j then u (r σ) else g i σ
        have hb₀ (i : ℕ) (hi : i ∈ range n) (σ : Ω) : 0 ≤ b i σ := by
          by_cases e : i = j
          · simpa [b,e] using hu₀ (r σ)
          · simpa [b,e] using gp i hi σ
        obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hu.continuousOn
        have hbB (i : ℕ) (hi : i ∈ range n) : ∃ M : ℝ, ∀ σ, b i σ ≤ M := by
          by_cases e : i = j
          · exact ⟨M,fun σ => by simpa [b,e] using hM ⟨r σ,Set.mem_univ _,rfl⟩⟩
          · simpa [b,e] using gb i hi
        have hbM (i : ℕ) (hi : i ∈ range n) : Measurable (b i) := by
          by_cases e : i = j
          · simpa [b,e,Function.comp_def] using (hu.comp hr).measurable
          · simpa [b,e] using gm i hi
        have hbD (i : ℕ) (hi : i ∈ range n) : DependsOn (b i) (zone o (scale t i) : Set Site) := by
          by_cases e : i = j
          · subst i
            intro σ τ hστ
            simp only [b,ite_true]
            apply congrArg u
            exact funext fun x => hστ x x.property
          · simpa [b,e] using gd i hi
        have hbC (i : ℕ) (hi : i ∈ range n) (hiS : i ∉ S) : Continuous (b i) := by
          by_cases e : i = j
          · simpa [b,e,Function.comp_def] using hu.comp hr
          · simpa [b,e] using gc i hi (by simp [e,hiS])
        have hTest := ih hS b hbM hb₀ hbB hbD hbC
        have hProd (σ : Ω) : (∏ i ∈ range n, b i σ) = w σ * u (r σ) := by
          rw [← prod_erase_mul (range n) (fun i => b i σ) hj]
          have hRest : (∏ i ∈ E, b i σ) = w σ :=
            prod_congr rfl fun i hi => by simp [b,(mem_erase.mp hi).1]
          change (∏ i ∈ E, b i σ) * b j σ = _
          rw [hRest]
          simp [b]
        have hProd' : (∏ i ∈ range n, ∫ σ, b i σ ∂ν i) =
            (∏ i ∈ E, ∫ σ, g i σ ∂ν i) * ∫ σ, u (r σ) ∂ν j := by
          rw [← prod_erase_mul (range n) (fun i => ∫ σ, b i σ ∂ν i) hj]
          have hRest : (∏ i ∈ E, ∫ σ, b i σ ∂ν i) = ∏ i ∈ E, ∫ σ, g i σ ∂ν i :=
            prod_congr rfl fun i hi => by simp [b,(mem_erase.mp hi).1]
          change (∏ i ∈ E, ∫ σ, b i σ ∂ν i) * (∫ σ, b j σ ∂ν j) = _
          rw [hRest]
          simp [b]
        simp_rw [hProd] at hTest
        rw [hProd',← mul_assoc] at hTest
        exact hTest
      obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw 2)
      let q (x : Pattern 2 A) := g j (fillRegion A (fun _ => s) x)
      have hq : Measurable q := (gm j hj).comp (continuous_fill A _).measurable
      have hqG (σ : Ω) : q (r σ) = g j σ :=
        gd j hj (fun x hx => by
          have hx' : x ∈ A := hx
          rw [fillRegion,dite_eq_left hx']
          rfl)
      obtain ⟨M,hM⟩ := gb j hj
      have hMeas := bounded_weighted_tests (μ := μ) (ν := ν j) hr.measurable hw hwI hw₀ hD hCut
        hq (fun _ => gp j hj _) (fun _ => hM _)
      simp_rw [hqG] at hMeas
      calc
        _ = ∫ σ, w σ * g j σ ∂μ :=
          integral_congr_ae (.of_forall fun σ => (prod_erase_mul (range n) (fun i => g i σ) hj).symm)
        _ ≤ _ := hMeas
        _ = _ := by
          change (C^n * (∏ i ∈ E, ∫ σ, g i σ ∂ν i)) * (∫ σ, g j σ ∂ν j) = _
          rw [mul_assoc,prod_erase_mul (range n) (fun i => ∫ σ, g i σ ∂ν i) hj]
  exact hs (range n) Subset.rfl f hm hp hb hd (fun _ hi he => (he hi).elim)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
