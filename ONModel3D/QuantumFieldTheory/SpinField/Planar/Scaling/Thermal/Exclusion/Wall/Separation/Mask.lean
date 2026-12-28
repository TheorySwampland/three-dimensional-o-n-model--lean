module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Opening
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Hole

/-! A test of a single charge suffices. Mask the conditional loss by
any event of the resampled wall and bound it by the probability of
an incorrect change of label on this event. Other charges need not
be distinguished from one another. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter Critical Uniqueness
open scoped Topology

variable {H J W : Set Site} {X Y : Reading} {E : Set Spin}

theorem Valid.mask (hx : Valid X) (hE : MeasurableSet E) : Valid (E.indicator X) := by
  refine ⟨hx.1.indicator hE,fun σ => ?_⟩
  by_cases he : σ ∈ E
  · rw [Set.indicator_of_mem he]
    exact hx.2 σ
  rw [Set.indicator_of_notMem he]
  exact ⟨le_rfl,zero_le_one⟩

def Reads (W : Set Site) (E : Set Spin) : Prop :=
  MeasurableSet E ∧ ∀ σ τ : Spin, (∀ x ∈ W, σ x = τ x) → (σ ∈ E ↔ τ ∈ E)

theorem Reads.indicator (h : Reads W E) (hx : DependsOn X W) :
    DependsOn (E.indicator X) W := by
  intro σ τ hσ
  by_cases he : σ ∈ E
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem ((h.2 _ _ hσ).mp he),hx hσ]
  rw [Set.indicator_of_notMem he,Set.indicator_of_notMem (mt (h.2 _ _ hσ).mpr he)]

theorem masked (hj : J ⊆ H) (hx : Valid X) (hy : Valid Y) (he : MeasurableSet E)
    {D : Set (Spin × Spin)} (hd : MeasurableSet D) (h : ∀ z : Spin × Spin,
      paste H z ∈ E → z ∉ D → Y (paste H z) = X z.1) :
    (∫ σ, E.indicator (fun τ => |Y τ - predictOld H X τ|) σ ∂replaced H J) ≤
      (jointDraw J).real D := by
  let B := predictOld H X
  have hB := predictOld_valid H hx
  let T : Reading := E.indicator fun σ => side (Y σ) (B σ)
  have ht : Measurable T :=
    (Measurable.ite (measurableSet_le hB.1 hy.1) measurable_const measurable_const).indicator he
  have hb (σ : Spin) : |T σ| ≤ 1 := by
    by_cases hσ : σ ∈ E
    · rw [show T σ = side (Y σ) (B σ) from Set.indicator_of_mem hσ _]
      unfold side
      split <;> norm_num
    simp [T,hσ]
  have hd' : Integrable (D.indicator fun _ => (1:ℝ)) (jointDraw J) :=
    (integrable_const _).indicator hd
  have h₁ := product_int H J hx ht hb
  have h₂ := product_int H J hB ht hb
  have hu := (hy.gap hB).mask he
  have hi := (hu.int (replaced H J)).comp_measurable (paste_measurable H)
  have hi' := integral_mono hi (hd'.add (h₁.sub' h₂)) fun z => by
    change E.indicator (fun σ => |Y σ - B σ|) (paste H z) ≤
      D.indicator (fun _ => (1:ℝ)) z + (X z.1 * T (paste H z) - B z.1 * T (paste H z))
    by_cases hz : paste H z ∈ E
    · have h₀ : B (paste H z) = B z.1 := paste_left H (predictOld_on H X) z
      have hT : T (paste H z) = side (Y (paste H z)) (B z.1) :=
        (Set.indicator_of_mem hz _).trans (congrArg (side _) h₀)
      rw [Set.indicator_of_mem hz,hT,h₀]
      refine (test_le ..).trans (add_le_add ?_ le_rfl)
      by_cases hD : z ∈ D
      · rw [Set.indicator_of_mem hD]
        exact abs_le.mpr ⟨by linarith only [(hy.2 (paste H z)).1,(hx.2 z.1).2],
          by linarith only [(hy.2 (paste H z)).2,(hx.2 z.1).1]⟩
      rw [Set.indicator_of_notMem hD,h z hz hD,sub_self,abs_zero]
    rw [Set.indicator_of_notMem hz,show T (paste H z) = 0 from Set.indicator_of_notMem hz _]
    simp only [mul_zero,sub_self,add_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) z
  rw [integral_add' hd' (h₁.sub' h₂),integral_sub h₁ h₂,pairing hj hx ht hb,
    sub_self,add_zero] at hi'
  rw [replaced,integral_map (paste_measurable H).aemeasurable hu.1.aestronglyMeasurable]
  exact hi'.trans_eq (integral_indicator_one hd)

theorem Valid.unmask (hx : Valid X) (he : MeasurableSet E) (μ : Measure Spin)
    [IsFiniteMeasure μ] :
    (∫ σ, X σ ∂μ) ≤ (∫ σ, E.indicator X σ ∂μ) + μ.real Eᶜ := by
  rw [← integral_indicator_one he.compl]
  erw [
    ← integral_add ((hx.mask he).int μ) ((integrable_const _).indicator he.compl)]
  refine integral_mono (hx.int μ)
    (((hx.mask he).int μ).add ((integrable_const _).indicator he.compl)) fun σ => ?_
  change X σ ≤ E.indicator X σ + Eᶜ.indicator (fun _ => (1:ℝ)) σ
  by_cases hσ : σ ∈ E
  · simp [hσ]
  simpa [hσ] using (hx.2 σ).2

variable {Γ : Type*} [AddCommGroup Γ] {g : Γ} {ι : Type*} {l : Filter ι}
  {H J W : ι → Set Site} {L : ι → Spin → Γ} {μ : ι → Measure Spin}

def conflict (H : Set Site) (L : Spin → Γ) (g : Γ) (E : Set Spin) :=
  {z : Spin × Spin | paste H z ∈ E ∧ L (paste H z) - L z.1 ≠ g}

def Match (l : Filter ι) (W H J : ι → Set Site) (L : ι → Spin → Γ)
    (μ : ι → Measure Spin) (g : Γ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ i in l, ∃ E, Reads (W i) E ∧
    (μ i).real Eᶜ < ε ∧ (jointDraw (J i)).real (conflict (H i) (L i) g E) < ε

variable [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

theorem Match.predict [∀ i, IsFiniteMeasure (μ i)] (hm : Match l W H J L μ g)
    (hj : ∀ i, J i ⊆ H i) (hw : ∀ i, H i ⊆ W i)
    (hl : ∀ i, Measurable (L i)) (hd : ∀ i, DependsOn (L i) (W i))
    (hu : Dominates l W (fun i => replaced (H i) (J i)) μ)
    {f : Γ → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun i => loss (μ i) (fun σ => f (L i σ - g))
      (predictOld (H i) (f ∘ L i))) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hD⟩ := hu _ (half_pos hε)
  filter_upwards [hD,hm _ (lt_min (half_pos hε) hδ)] with i h₁ h₂
  obtain ⟨E,he,hsmall,hwrong⟩ := h₂
  let X := f ∘ L i
  let Y := fun σ => f (L i σ - g)
  have hx : Valid X := ⟨(measurable_of_countable f).comp (hl i),fun _ => hf _⟩
  have hy : Valid Y :=
    ⟨(measurable_of_countable (fun k => f (k - g))).comp (hl i),fun _ => hf _⟩
  have hb := predictOld_valid (H i) hx
  have hu' : DependsOn Y (W i) := fun _ _ h' => congrArg (fun x => f (x-g)) (hd i h')
  have hc : MeasurableSet (conflict (H i) (L i) g E) := by
    have ha : Measurable (fun z : Spin × Spin => L i (paste (H i) z) - L i z.1) :=
      (measurable_of_countable (fun z : Γ × Γ => z.1 - z.2)).comp
        (((hl i).comp (paste_measurable _)).prodMk ((hl i).comp measurable_fst))
    exact (he.1.preimage (paste_measurable _)).inter (ha (measurableSet_singleton g)).compl
  have hv := masked (hj i) hx hy he.1 hc fun z hz hz' => by
    have hh : L i (paste (H i) z) - L i z.1 = g :=
      Classical.byContradiction fun h' => hz' ⟨hz,h'⟩
    change f (L i (paste (H i) z) - g) = f (L i z.1)
    rw [← hh,sub_sub_cancel]
  have hu'' := h₁ _ ((hy.gap hb).mask he.1)
    (he.indicator (gap_on hu' ((predictOld_on _ _).mono (hw i))))
    (hv.trans_lt (hwrong.trans_le (min_le_right ..)))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ loss (μ i) Y (predictOld (H i) X) from
    integral_nonneg fun _ => abs_nonneg _)]
  exact ((hy.gap hb).unmask he.1 (μ i)).trans_lt
    ((add_lt_add hu'' (hsmall.trans_le (min_le_left ..))).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
