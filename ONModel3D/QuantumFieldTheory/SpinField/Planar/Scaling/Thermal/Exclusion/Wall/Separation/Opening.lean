module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Hole

/-! Only one planar hole is needed for the annular field. The local
label is measured in the vacuum. The full angular chamber code enters
only through its change under resampling and its two angular sectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter Critical Uniqueness
open scoped Topology

variable {Γ : Type*} [AddCommGroup Γ] {χ : Γ} {ι : Type*} {l : Filter ι}
  {D H J R W : ι → Set Site} {L q : ι → Spin → Γ} {f : Γ → ℝ}
  {μ : ι → Measure Spin}

/-- Start in the vacuum and redraw a single hole. The chamber label
on the new wall is the difference of the two local labels. -/
def Increment (l : Filter ι) (H J : ι → Set Site) (L q : ι → Spin → Γ) : Prop :=
  Tendsto (fun i => (jointDraw (J i)).real
    {z | L i (paste (H i) z) - q i (paste (H i) z) ≠ L i z.1}) l (𝓝 0)

variable [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

omit [AddCommGroup Γ] in
private theorem code {L : Spin → Γ} (hl : Measurable L)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : Valid (f ∘ L) :=
  ⟨(measurable_of_countable f).comp hl,fun _ => hf _⟩

private theorem diff {L q : Spin → Γ} (hl : Measurable L) (hq : Measurable q) :
    Measurable (fun σ => L σ - q σ) :=
  (measurable_of_countable (fun z : Γ × Γ => z.1 - z.2)).comp (hl.prodMk hq)

theorem Increment.paste_loss (hi : Increment l H J L q) (hj : ∀ i, J i ⊆ H i)
    (hl : ∀ i, Measurable (L i)) (hq : ∀ i, Measurable (q i))
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun i => loss (replaced (H i) (J i)) (fun σ => f (L i σ - q i σ))
      (predictOld (H i) (f ∘ L i))) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro i
  refine (loss_le_defect (hj i) (code (hl i) hf) (code (diff (hl i) (hq i)) hf)).trans ?_
  have hm := (diff (hl i) (hq i)).comp (paste_measurable (H i))
  refine miss_le (measurableSet_eq_fun hm ((hl i).comp measurable_fst)).compl ?_ ?_
  · intro z
    have h₁ := hf (L i (paste (H i) z) - q i (paste (H i) z))
    have h₂ := hf (L i z.1)
    apply abs_le.mpr
    simp only [Function.comp_apply]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  · intro z hz
    have he : L i (paste (H i) z) - q i (paste (H i) z) = L i z.1 :=
      Classical.byContradiction hz
    simp only [Function.comp_apply,he,sub_self,abs_zero]

theorem Sector.predict [∀ i, IsFiniteMeasure (μ i)] (hs : Sector l μ q χ)
    (hi : Increment l H J L q) (hj : ∀ i, J i ⊆ H i) (hw : ∀ i, H i ⊆ W i)
    (hl : ∀ i, Measurable (L i)) (hq : ∀ i, Measurable (q i))
    (hd : ∀ i, DependsOn (L i) (W i)) (hsq : ∀ i, DependsOn (q i) (W i))
    (hu : Dominates l W (fun i => replaced (H i) (J i)) μ)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun i => loss (μ i) (fun σ => f (L i σ - χ))
      (predictOld (H i) (f ∘ L i))) l (𝓝 0) := by
  let Y := fun i σ => f (L i σ - q i σ)
  let B := fun i => predictOld (H i) (f ∘ L i)
  have hv (i) : Valid (Y i) := code (diff (hl i) (hq i)) hf
  have hb (i) : Valid (B i) := predictOld_valid _ (code (hl i) hf)
  have hy (i) : DependsOn (Y i) (W i) :=
    fun _ _ he => congrArg f (congrArg₂ (· - ·) (hd i he) (hsq i he))
  have he : Tendsto (fun i => loss (μ i) (Y i) (B i)) l (𝓝 0) :=
    hu.transfer (fun i => (hv i).gap (hb i))
      (fun i => gap_on (hy i) ((predictOld_on _ _).mono (hw i)))
      (hi.paste_loss hj hl hq hf)
  have hz := (hs.shift hq L hf).add he
  rw [add_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  exact fun i => triangle (code (diff (hl i) (measurable_const (a := χ))) hf) (hv i) (hb i)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {j : ι → ℕ} {t : ℝ} {P : ι → Pair}

/-- D and R are two neighborhoods of the hole and of the remainder,
respectively. Neither neighborhood needs to contain the entire wall W.
Only the control ring J must be included in the angular remainder H. -/
theorem opening (h : Realizes ν S p u Q) (hS : IsRawField S) (hχ : χ ≠ 0)
    (hi : Increment l H J L q) (hj : ∀ i, J i ⊆ H i)
    (hw : ∀ i, H i ⊆ W i) (hr : ∀ i, H i ⊆ R i)
    (hl : ∀ i, Measurable (L i)) (hq : ∀ i, Measurable (q i))
    (hd : ∀ i, DependsOn (L i) (D i)) (hlw : ∀ i, DependsOn (L i) (W i))
    (hqw : ∀ i, DependsOn (q i) (W i))
    (ha : ∀ f : Γ → ℝ, (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      Strong h l j t D (fun i => f ∘ L i))
    (ht : Weak h l j t H R)
    (hD : Dominates l D (fun _ => vacuum) (fun i => (fieldMeasure (P i)).toMeasure))
    (hR : Dominates l R (fun _ => vacuum) (fun i => (fieldMeasure (P i)).toMeasure))
    (hu : Dominates l W (fun i => replaced (H i) (J i)) (fun _ => vacuum))
    (hv : Dominates l W (fun i => replaced (H i) (J i))
      (fun i => (fieldMeasure (P i)).toMeasure))
    (h₀ : Sector l (fun _ => vacuum) q 0)
    (h₁ : Sector l (fun i => (fieldMeasure (P i)).toMeasure) q χ) :
    Clear h l j P t := by
  obtain ⟨f,hf,hgap⟩ := colour hχ
  have hA (i) := code (hl i) hf
  have hB (i) := predictOld_valid (H i) (hA i)
  have hC (i) := code (diff (hl i) (measurable_const (a := χ))) hf
  have hne := h₀.predict hi hj hw hl hq hlw hqw hu hf
  simp only [sub_zero] at hne
  exact clear h hS (by norm_num : (0:ℝ) < 1/2) hA hB hC (fun i σ => hgap (L i σ))
    (fun i _ _ he => congrArg f (hd i he)) (fun i => predictOld_on (H i) _) hr
    (ha f hf) ht hD hR hne (h₁.predict hi hj hw hl hq hlw hqw hv hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
