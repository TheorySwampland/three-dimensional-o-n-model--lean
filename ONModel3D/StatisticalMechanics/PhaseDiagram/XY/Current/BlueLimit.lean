module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlueVolume
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LimitMoment

/-! The bond inequality with an exterior cylinder test passes to the
infinite current. The test is bounded, but the bond count is unbounded.
The same factorial envelope controls their product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace XY
namespace Current

variable {Λ : Finset Site} {β : ℝ} {F : Counts → ℝ}

/-- A reading on a fixed finite set of directed arrows. -/
def LocalCounts (F : Counts → ℝ) : Prop :=
  ∃ S : Finset LatticeArrow, ∀ m n : Counts, (∀ a ∈ S, m a = n a) → F m = F n

theorem LocalCounts.measurable (h : LocalCounts F) : Measurable F := by
  obtain ⟨S,hs⟩ := h
  have he : F = (F ∘ pad (arrows S)) ∘ sample (arrows S) := by
    funext m
    exact hs _ _ (fun a ha => (pad_apply (arrows S) (sample (arrows S) m) ⟨a,ha⟩).symm)
  rw [he]
  exact (measurable_of_countable _).comp (measurable_sample _)

variable {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}

theorem tendsto_local_counts (c : Colour) (hβ : 0 ≤ β) (hl : LocalCounts F)
    (hf : ∀ m, F m ∈ Set.Icc (0:ℝ) 1) (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => ∫ m, F m ∂(volume c hβ (Ω i)).toMeasure) l
      (𝓝 (∫ m, F m ∂(limitLaw c hβ).toMeasure)) := by
  obtain ⟨S,hs⟩ := hl
  let j := arrows S
  let G := fun m => F (pad j m)
  let A := fun _ : ↥S => β/2
  have hn : 0 ≤ weight A := weight_nonneg (fun _ => div_nonneg hβ zero_le_two)
  have hg : Summable (fun m => G m * weight A m) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (hf _).1 (hn m))
      (fun m => mul_le_of_le_one_left (hn m) (hf _).2) (summable_weight A)
  have he (m : Counts) : G (sample j m) = F m :=
    hs _ _ (fun a ha => pad_apply j (sample j m) ⟨a,ha⟩)
  simpa only [he] using tendsto_sample_integral c hβ j
    (F := G) (fun _ => (hf _).1) hg hΩ

theorem tendsto_local_count_mul (c : Colour) (hβ : 0 ≤ β) (hl : LocalCounts F)
    (hf : ∀ m, F m ∈ Set.Icc (0:ℝ) 1) (e : LatticeBond)
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => ∫ m, F m * (count m e : ℝ) ∂(volume c hβ (Ω i)).toMeasure) l
      (𝓝 (∫ m, F m * (count m e : ℝ) ∂(limitLaw c hβ).toMeasure)) := by
  obtain ⟨S,hs⟩ := hl
  let T := S ∪ ({e} ×ˢ (Finset.univ : Finset Bool))
  let j := arrows T
  let b (d : Bool) : ↥T :=
    ⟨(e,d),Finset.mem_union_right _ (Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _,Finset.mem_univ _⟩)⟩
  let G := fun m => F (pad j m) * ((m (b true) : ℝ) + m (b false))
  let A := fun _ : ↥T => β/2
  have hn : 0 ≤ weight A := weight_nonneg (fun _ => div_nonneg hβ zero_le_two)
  have hG (m) : 0 ≤ G m := mul_nonneg (hf _).1 (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have ht (d : Bool) : Summable (fun m => (m (b d) : ℝ) * weight A m) := by
    simpa only [falling_single] using summable_falling_weight A (Pi.single (b d) 1)
  have hg : Summable (fun m => G m * weight A m) := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (hG m) (hn m)) ?_
      ((ht true).add (ht false))
    intro m
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hf _).2) (hn m)
  have he (m : Counts) : G (sample j m) = F m * (count m e : ℝ) := by
    have hm : F (pad j (sample j m)) = F m :=
      hs _ _ (fun a ha => pad_apply j (sample j m) ⟨a,Finset.mem_union_left _ ha⟩)
    unfold G
    rw [hm,count,Nat.cast_add]
    rfl
  simpa only [he] using tendsto_sample_integral c hβ j hG hg hΩ

theorem blue_limit_lower (c : Colour) (hβ : 0 ≤ β) (e : ↥(internalBonds Λ))
    (hl : LocalCounts F) (hf : ∀ m, F m ∈ Set.Icc (0:ℝ) 1) (hout : Outside Λ F) :
    β * readings (freeLaw β Λ) (bondValue 2 e.val) *
        (∫ m, F m ∂(limitLaw c hβ).toMeasure) ≤
      ∫ m, F m * (count m e.val : ℝ) ∂(limitLaw c hβ).toMeasure := by
  refine le_of_tendsto_of_tendsto
    ((tendsto_local_counts c hβ hl hf (Ω := id) (fun S => eventually_ge_atTop S)).const_mul _)
    (tendsto_local_count_mul c hβ hl hf e.val (Ω := id) (fun S => eventually_ge_atTop S)) ?_
  filter_upwards [eventually_ge_atTop Λ] with Ω h
  exact blue_volume_lower c hβ h e hl.measurable hf hout

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
