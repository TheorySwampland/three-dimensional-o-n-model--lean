module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

/-! A single prescribed nonzero charge can be detected by one real
reading with separation at least one half. No finite charge group or
character separating all of its elements is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter
open scoped Topology

variable {Γ : Type*} [AddCommGroup Γ] {χ : Γ}

private theorem colour_finite (hχ : χ ≠ 0) (s : Finset Γ) :
    ∃ f : Γ → Fin 3, ∀ x ∈ s, x - χ ∈ s → f x ≠ f (x - χ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨f,hf⟩ := ih
    have choose : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
    obtain ⟨k,h₁,h₂⟩ := choose (f (x-χ)) (f (x+χ))
    refine ⟨Function.update f x k,?_⟩
    intro y hy hy'
    by_cases hx : y = x
    · subst y
      have he : x-χ ≠ x := fun h => hχ (sub_eq_self.mp h)
      rw [Function.update_self,Function.update_of_ne he]
      exact h₁
    rw [Function.update_of_ne hx]
    by_cases he : y-χ = x
    · rw [he,Function.update_self,sub_eq_iff_eq_add.mp he]
      exact h₂.symm
    rw [Function.update_of_ne he]
    exact hf _ ((Finset.mem_insert.mp hy).resolve_left hx)
      ((Finset.mem_insert.mp hy').resolve_left he)

theorem colour (hχ : χ ≠ 0) :
    ∃ f : Γ → ℝ, (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧ ∀ x, 1/2 ≤ |f x - f (x-χ)| := by
  classical
  let A := fun x : Γ => {f : Γ → Fin 3 | f x ≠ f (x - χ)}
  have ha (x : Γ) : IsClosed (A x) := by
    have hc : Continuous (fun f : Γ → Fin 3 => (f x, f (x - χ))) :=
      (continuous_apply x).prodMk (continuous_apply (x - χ))
    have hs : IsClosed {z : Fin 3 × Fin 3 | z.1 ≠ z.2} := (Set.toFinite _).isClosed
    exact hs.preimage hc
  have hs (s : Finset Γ) : (Set.univ ∩ ⋂ x ∈ s, A x).Nonempty := by
    obtain ⟨f,hf⟩ := colour_finite hχ (s ∪ s.image (· - χ))
    refine ⟨f,Set.mem_univ _,Set.mem_iInter₂.mpr fun x hx => ?_⟩
    exact hf x (Finset.mem_union_left _ hx)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  obtain ⟨f,_,hf⟩ := isCompact_univ.inter_iInter_nonempty A ha hs
  have he (i j : Fin 3) (h : i ≠ j) : 1/2 ≤ |(i.val:ℝ)/2 - (j.val:ℝ)/2| := by
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num
  refine ⟨fun x => (f x).val/2,fun x => ?_,fun x => he _ _ (Set.mem_iInter.mp hf x)⟩
  have hu : ((f x).val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (f x).isLt
  exact ⟨by positivity,by linarith⟩

theorem miss_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Ω → ℝ} {E : Set Ω} (he : MeasurableSet E)
    (hb : ∀ ω, F ω ≤ 1) (hz : ∀ ω ∉ E, F ω = 0) :
    (∫ ω, F ω ∂μ) ≤ μ.real E := by
  by_cases hi : Integrable F μ
  · rw [← integral_indicator_one he]
    refine integral_mono hi ((integrable_const _).indicator he) fun ω => ?_
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h]
      exact hb _
    rw [Set.indicator_of_notMem h,hz ω h]
  rw [integral_undef hi]
  exact measureReal_nonneg

variable {ι : Type*} {l : Filter ι} {q L : ι → Spin → Γ} {ν : ι → Measure Spin}

def Sector (l : Filter ι) (ν : ι → Measure Spin) (q : ι → Spin → Γ) (χ : Γ) : Prop :=
  Tendsto (fun i => (ν i).real {σ | q i σ ≠ χ}) l (𝓝 0)

variable [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

theorem Sector.shift [∀ i, IsFiniteMeasure (ν i)] (h : Sector l ν q χ)
    (hq : ∀ i, Measurable (q i)) (L : ι → Spin → Γ)
    {f : Γ → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun i => loss (ν i) (fun σ => f (L i σ - χ))
      (fun σ => f (L i σ - q i σ))) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro i
  refine miss_le ((hq i (measurableSet_singleton χ)).compl) ?_ ?_
  · intro σ
    apply abs_le.mpr
    have ha := hf (L i σ - χ)
    have hb := hf (L i σ - q i σ)
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  · intro σ hσ
    have he : q i σ = χ := Classical.byContradiction hσ
    simp only [he,sub_self,abs_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
