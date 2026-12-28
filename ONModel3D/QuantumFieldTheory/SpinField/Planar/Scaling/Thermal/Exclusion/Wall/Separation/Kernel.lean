module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Margin

/-! Conditional redraw has two useful monotonicity properties.
It preserves uniform absolute continuity of observations on the
retained part, and conditioning the new observation can only reduce
its error against an old one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped ProbabilityTheory

variable {H J D : Set Site} {X Y : Reading}

def resample (μ : Measure Spin) (H J : Set Site) :=
  (μ ⊗ₘ redraw J).map (paste H)

theorem average_valid (H J : Set Site) (hx : Valid X) : Valid (average H J X) := by
  refine ⟨average_measurable H J hx.1,fun σ => ⟨?_,?_⟩⟩
  · exact integral_nonneg fun τ => (hx.2 _).1
  exact (le_abs_self _).trans (average_bound H J hx.abs σ)

theorem average_scope (H J : Set Site) (hd : DependsOn X D) :
    DependsOn (average H J X) ((D ∩ H) ∪ J) := by
  classical
  intro σ τ he
  have hk := (redraw_on J).mono (Set.subset_union_right (s := D ∩ H)) he
  unfold average
  rw [hk]
  refine integral_congr_ae (.of_forall fun η => hd ?_)
  intro x hx
  by_cases hu : x ∈ H
  · rw [paste,paste,keep_mem _ _ hu,keep_mem _ _ hu]
    exact he x (.inl ⟨hx,hu⟩)
  simp [paste,keep,hu]

theorem integral_resample (μ : Measure Spin) [IsFiniteMeasure μ] (H J : Set Site)
    (hx : Valid X) :
    (∫ σ, X σ ∂resample μ H J) = ∫ σ, average H J X σ ∂μ := by
  have hi : Integrable (X ∘ paste H) (μ ⊗ₘ redraw J) :=
    .of_bound (hx.1.comp (paste_measurable H)).aestronglyMeasurable 1
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hx.abs _)
  rw [resample,integral_map (paste_measurable H).aemeasurable hx.1.aestronglyMeasurable]
  exact Measure.integral_compProd hi

theorem Dominates.resample {ι : Type*} {l : Filter ι} {μ ν : ι → Measure Spin}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] {h j d w : ι → Set Site}
    (hu : Dominates l w μ ν) (hw : ∀ᶠ i in l, (d i ∩ h i) ∪ j i ⊆ w i) :
    Dominates l d (fun i => Patch.resample (μ i) (h i) (j i))
      (fun i => Patch.resample (ν i) (h i) (j i)) := by
  intro ε hε
  obtain ⟨δ,hδ,ht⟩ := hu _ hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ht,hw] with i hi hi' X hx hd hb
  rw [integral_resample _ _ _ hx] at hb ⊢
  exact hi _ (average_valid _ _ hx) ((average_scope _ _ hd).mono hi') hb

theorem redraw_loss (hx : Valid X) (hy : Valid Y) (hd : DependsOn X H)
    (he : DependsOn Y D) (hh : D ∩ H ⊆ J) :
    loss vacuum X (predictOld J Y) ≤ loss (replaced H J) X Y := by
  let Z := fun z : Spin × Spin => |X z.1 - Y z.2|
  have hz : Measurable Z := ((hx.1.comp measurable_fst).sub (hy.1.comp measurable_snd)).abs
  have hb (z : Spin × Spin) : Z z ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith only [(hx.2 z.1).1,(hx.2 z.1).2,(hy.2 z.2).1,(hy.2 z.2).2]
  have hi : Integrable Z (jointDraw J) := .of_bound hz.aestronglyMeasurable 1
    (.of_forall fun z => (Real.norm_of_nonneg (abs_nonneg _)).trans_le (hb z))
  have hm : Valid (fun σ => ∫ τ, Z (σ,τ) ∂redraw J σ) := by
    refine ⟨hz.stronglyMeasurable.integral_kernel_prod_right'.measurable,fun σ => ⟨?_,?_⟩⟩
    · exact integral_nonneg fun τ => abs_nonneg _
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one,one_mul] using
      norm_integral_le_of_norm_le_const (μ := redraw J σ) (f := fun τ => Z (σ,τ)) (C := 1)
        (.of_forall fun τ => (Real.norm_of_nonneg (abs_nonneg _)).trans_le (hb (σ,τ)))
  have hu : loss (replaced H J) X Y = ∫ z, Z z ∂jointDraw J := by
    rw [loss,replaced,integral_map (paste_measurable H).aemeasurable
      (hx.gap hy).1.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [pasted_right hh he] with z hz'
    rw [paste_left _ hd,hz']
  rw [hu,jointDraw,Measure.integral_compProd hi]
  refine integral_mono ((hx.gap (predictOld_valid J hy)).int vacuum) (hm.int vacuum) fun σ => ?_
  have hc := abs_integral_le_integral_abs (μ := redraw J σ) (f := fun τ => X σ - Y τ)
  rw [integral_sub (integrable_const _) (hy.int _),integral_const,probReal_univ,one_smul] at hc
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
