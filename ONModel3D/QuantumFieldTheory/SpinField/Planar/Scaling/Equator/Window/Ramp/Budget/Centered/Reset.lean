module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Density

/-! Integrate out the labels private to one side of a Gaussian experiment.
The test is nonnegative and can be unbounded. Its integral is preserved
against every nonnegative factor read by the other side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered

open MeasureTheory Finset White
open scoped ENNReal

def Reads (A : Finset Label) (f : Sample → ℝ≥0∞) : Prop :=
  ∀ x y, (∀ i ∈ A, same i x y) → f x = f y

variable {A B Z : Finset Label} {f : Sample → ℝ≥0∞}

theorem Reads.mono (hf : Reads A f) (h : A ⊆ B) : Reads B f :=
  fun x y e => hf x y fun i hi => e i (h hi)

theorem Reads.on {J : Finset Site} {D : Finset Tag}
    (hf : Reads (labels J D) f) : On J D f := by
  intro x y ht hn
  apply hf x y
  intro i hi
  rcases mem_union.mp hi with h|h
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ht j hj
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact hn j hj

def Preserves (B : Finset Label) (f g : Sample → ℝ≥0∞) : Prop :=
  ∀ t : Sample → ℝ≥0∞, Measurable t → Reads B t →
    (∫⁻ p, f p * t p ∂base) = ∫⁻ p, g p * t p ∂base

private theorem one {i : Label} (hi : i ∉ B) (hm : Measurable f) (hf : Reads A f) :
    ∃ g, Measurable g ∧ Reads (A.erase i) g ∧ Preserves B f g := by
  obtain ⟨X,inst,⟨w⟩⟩ := White.independent i
  let g := fun p => ∫⁻ z, f (w.put (p,z)) ∂w.ρ.toMeasure
  refine ⟨g,(hm.comp w.fresh.measurable).lintegral_prod_right',?_,?_⟩
  · intro p q he
    apply lintegral_congr
    intro z
    apply hf
    intro j hj
    apply w.matchAt
    by_cases h : j = i
    · exact Or.inl h
    · exact Or.inr (he _ (mem_erase.mpr ⟨h,hj⟩))
  · intro t ht hu
    have H : Measurable (fun p => f p * t p) := hm.mul ht
    have hp : Measurable (fun z => f (w.put z) * t (w.put z)) := H.comp w.fresh.measurable
    rw [← w.fresh.lintegral_comp H, lintegral_prod _ hp.aemeasurable]
    apply lintegral_congr
    intro p
    have he (z : X) : t (w.put (p,z)) = t p :=
      hu _ _ fun j hj => w.fixed _ _ _ (ne_of_mem_of_not_mem hj hi)
    simp only [he]
    exact lintegral_mul_const _ (hm.comp
      (w.fresh.measurable.comp (measurable_const.prodMk measurable_id)))

private theorem discard (hd : Disjoint Z B) (hm : Measurable f) (hf : Reads A f) :
    ∃ g, Measurable g ∧ Reads (A \ Z) g ∧ Preserves B f g := by
  induction Z using Finset.induction_on with
  | empty =>
    rw [sdiff_empty]
    exact ⟨f,hm,hf,fun _ _ _ => rfl⟩
  | @insert i Z _ ih =>
    obtain ⟨hi,hz⟩ := disjoint_insert_left.mp hd
    obtain ⟨g,hg,ha,hp⟩ := ih hz
    obtain ⟨u,hu,hb,hq⟩ := one hi hg ha
    rw [sdiff_insert]
    exact ⟨u,hu,hb,fun t ht hr => (hp t ht hr).trans (hq t ht hr)⟩

theorem private_average (B : Finset Label) (hm : Measurable f) (hf : Reads A f) :
    ∃ g, Measurable g ∧ Reads (A ∩ B) g ∧ Preserves B f g := by
  simpa only [sdiff_sdiff_self_left] using
    discard (Z := A \ B) (B := B) (disjoint_sdiff.symm) hm hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
end
