module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Retain

/-! A comparison on the ordinary sector suffices to identify
the unlabelled product after forgetting the hole. Adding the same
vacuum kernel then recovers the full unlabelled comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter

variable {ι : Type*} {l : Filter ι} {A B G J E : ι → Set Site}
  {C : ι → Set Spin} {μ : ι → Measure Spin}

theorem Dominates.restrict_right [∀ i, IsFiniteMeasure (μ i)] (l : Filter ι)
    (E : ι → Set Site) (C : ι → Set Spin) :
    Dominates l E μ (fun i => (μ i).restrict (C i)) := by
  intro ε hε
  refine ⟨ε,hε,.of_forall fun i X hx _ ht => ?_⟩
  exact (setIntegral_le_integral (hx.int _) (.of_forall fun σ => (hx.2 σ).1)).trans_lt ht

theorem forget_hole
    (hd : ∀ᶠ i in l, Division (A i) (B i) (E i) (G i) (J i))
    (hc : ∀ᶠ i in l, Reads (A i ∩ B i) (C i))
    (hm : Mutual l E (fun _ => vacuum)
      (fun i => (both (A i) (B i) (G i) (J i)).restrict (C i))) :
    Mutual l (fun i => E i ∩ G i) (fun _ => vacuum)
      (fun i => both (A i) (B i) (G i) (J i)) := by
  constructor
  · intro ε hε
    obtain ⟨δ,hδ,h₁⟩ := hm.2 _ hε
    obtain ⟨η,hη,h₂⟩ := hm.1 _ hδ
    refine ⟨η,hη,?_⟩
    filter_upwards [hd,hc,h₁,h₂] with i hi hi' ha hb X hx hs hX
    rw [fork_kept _ _ _ hx (hs.mono Set.inter_subset_right)]
    have hq := hb X hx (hs.mono Set.inter_subset_left) hX
    rw [fork_restrict _ _ hi' hx] at hq
    exact ha _ (fork_valid _ _ _ hx) ((fork_plane _ _ _ _).mono hi.plane) hq
  exact ((Dominates.restrict_right l E C).trans hm.2).smaller
    (.of_forall fun _ => Set.inter_subset_left)

theorem refill_hole
    (hd : ∀ᶠ i in l, Division (A i) (B i) (E i) (G i) (J i))
    (hc : ∀ᶠ i in l, Reads (A i ∩ B i) (C i))
    (hm : Mutual l E (fun _ => vacuum)
      (fun i => (both (A i) (B i) (G i) (J i)).restrict (C i))) :
    Mutual l E (fun i => replaced (G i) (J i))
      (fun i => both (A i) (B i) (G i) (J i)) := by
  have hf := forget_hole hd hc hm
  have he : ∀ᶠ i in l, (E i ∩ G i) ∪ J i ⊆ E i ∩ G i := hd.mono fun _ h =>
    Set.union_subset Set.Subset.rfl (h.ring.trans
      (Set.subset_inter h.band_le Set.inter_subset_right))
  have hu : Mutual l E (fun i => replaced (G i) (J i))
      (fun i => resample (both (A i) (B i) (G i) (J i)) (G i) (J i)) :=
    ⟨hf.1.resample he,hf.2.resample he⟩
  exact hu.trans (Mutual.same (hd.mono fun i hi X hx hs => hi.replace hx hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
