module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Angular

/-! A magnetic label can use different approximating windows on
different neighborhoods. Agreement of its angular representatives
persists under a change of law local to either representative and a
common magnetic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}

def Localized (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (D : ι → Set Site) (g : I → Annulus t) (b : (I → ℝ) → Γ) : Prop :=
  ∀ k, ∀ ε > (0:ℝ), ∃ F : Decision I, chargeCost (record g Q) b k F < ε ∧
    ∀ᶠ i in l, DependsOn ((F.pull g).lattice h (j i)) (D i)

omit [Countable Γ] in
theorem Supported.localized (hs : Supported h l j D g) (hb : Measurable b) :
    Localized h l j D g b := by
  intro k ε hε
  obtain ⟨F,hF⟩ := Decision.event (μ := record g Q) (hb (measurableSet_singleton k)) hε
  exact ⟨F,hF,hs.decision F⟩

omit [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] in
theorem Localized.access (hs : Localized h l j B g b) (hS : IsRawField S) :
    Access h l j B g b := by
  intro k ε hε
  obtain ⟨F,hF,hs'⟩ := hs k ε hε
  let X := fun i => (F.pull g).lattice h (j i)
  let Y := fun i => if DependsOn (X i) (B i) then X i else (0 : Reading)
  refine ⟨F,Y,hF,fun i => ?_,fun i => ?_,?_⟩
  · unfold Y
    split
    · exact lattice_valid h hS _ _
    exact ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  · unfold Y
    split
    · assumption
    exact fun _ _ _ => rfl
  filter_upwards [hs'] with i hi
  change loss vacuum (X i) (Y i) < ε
  have he : Y i = X i := ite_eq_left hi
  simpa [he,loss] using hε

namespace Table

variable {M : ι → Spin → Γ} {H U : ι → Set Site} {μ : ι → Measure Spin}

omit [Countable Γ] in
theorem valid (ha : Table h l j g L b) (k : Γ) (i : ι) : Valid (entry L k i) :=
  (show Valid (1 : Reading) from ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask
    (ha.observed i (measurableSet_singleton k))

omit [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] in
theorem on_patch (hl : ∀ i, DependsOn (L i) (B i)) (k : Γ) (i : ι) :
    DependsOn (entry L k i) (B i) := by
  intro σ τ he
  simp only [entry,Set.indicator,Set.mem_ofPred_eq,hl i he,Pi.one_apply]

omit [Countable Γ] in
theorem localized (ha : Table h l j g L b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hs : Localized h l j D g b) (k : Γ) :
    Strong h l j t D (entry L k) := by
  intro ε hε
  obtain ⟨F,hF,hs'⟩ := hs k ε hε
  exact ⟨F.pull g,hs'.and ((ha.cost hν hS hj k F).eventually_lt_const hF)⟩

omit [Countable Γ] in
theorem coincide [∀ i, IsFiniteMeasure (μ i)]
    (ha : Table h l j g L b) (hb : Table h l j g M b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hl : ∀ i, DependsOn (L i) (B i)) (hm : ∀ i, DependsOn (M i) (H i))
    (hu : Localized h l j U g b)
    (h₁ : Dominates l (fun i => B i ∪ U i) (fun _ => vacuum) μ)
    (h₂ : Dominates l (fun i => H i ∪ U i) (fun _ => vacuum) μ) (k : Γ) :
    Tendsto (fun i => loss (μ i) (entry L k i) (entry M k i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h₃⟩ := h₁ _ (half_pos hε)
  obtain ⟨η,hη,h₄⟩ := h₂ _ (half_pos hε)
  obtain ⟨F,hF,hs⟩ := hu k _ (lt_min hδ hη)
  have h₅ := (ha.cost hν hS hj k F).eventually_lt_const (hF.trans_le (min_le_left ..))
  have h₆ := (hb.cost hν hS hj k F).eventually_lt_const (hF.trans_le (min_le_right ..))
  filter_upwards [h₃,h₄,h₅,h₆,hs] with i h₇ h₈ h₉ h₁₀ hs'
  have hx := lattice_valid h hS (F.pull g) (j i)
  have hy := ha.valid k i
  have hz := hb.valid k i
  have hu' := h₇ _ (hy.gap hx) (gap_on ((on_patch hl k i).mono Set.subset_union_left)
    (hs'.mono Set.subset_union_right)) h₉
  have hv' := h₈ _ (hz.gap hx) (gap_on ((on_patch hm k i).mono Set.subset_union_left)
    (hs'.mono Set.subset_union_right)) h₁₀
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ loss _ _ _ from
    integral_nonneg fun _ => abs_nonneg _)]
  refine (triangle hy hx hz).trans_lt ?_
  rw [loss_symm (μ i) _ (entry M k i)]
  exact (add_lt_add hu' hv').trans_eq (add_halves ε)

end Table
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
