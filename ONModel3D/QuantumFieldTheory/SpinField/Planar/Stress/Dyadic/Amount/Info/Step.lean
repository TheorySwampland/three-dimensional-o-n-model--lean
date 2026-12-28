module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Evolve

/-!
# A step and the stopping alternatives

One root advances at a time. Its neighboring testers are charged to
that root only, even if several trees are nearby. All other summands
remain unchanged.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe

open MeasureTheory Critical NonGaussian Filter
open Gap.Report (Test)

variable {Ω : Type} [MeasurableSpace Ω] {V₀ O A U V : Finset Site}
    {P : World Ω V₀} {F : Forest O} {n : ℕ} {x y : Ω} {o : ↥O} {v : Site}
    {f g : Ω → ℝ} {C D : ℝ}

theorem State.step (h : State P A n V x y F) (hg : Guard V₀ O A n)
    (hf : Test f C) (hg' : Test g D) (hl : (F o).seen.card < n)
    (hc : F.candidate V o v)
    (ih : ∀ U, U ⊂ V → ∀ {z w : Ω} {G : Forest O},
      State P A n U z w G → P.value U z w f g ≤ G.weight) :
    P.value V x y f g ≤ F.weight := by
  obtain ⟨hv,hfree,ha⟩ := hc
  let T := F o
  have hnew := (h.stable o).fresh v hv
  have hclear := (h.stable o).clear v hv
  rw [F.split o]
  change _ ≤ F.rest o + price T.marks.card T.seen.card T.debit
  rcases le_total (P.gap V x y v) threshold with hq|hq
  · have hd : ∀ u ∈ V, u ∉ V.erase v → u = v := by
      intro u hu hn
      exact Classical.byContradiction fun hne => hn (Finset.mem_erase.mpr ⟨hne,hu⟩)
    have hx (x z : Ω) : P.toBlocks.fixed V (P.write v x z) x :=
      P.toBlocks.write_fixed hv x z
    have hs : ∀ u ∈ V, u ∉ V.erase v → u ∈ patch v := by
      intro u hu he
      rw [hd u hu he]
      exact center_patch v
    have hzero (a b : Ω) : 0 ≤ P.score v a + P.score v b :=
      add_nonneg (P.positive v a) (P.positive v b)
    refine P.single_price hf hg' (h.subset hv) hv (h.known hg hv hfree) hq ?_ ?_
    · intro z
      have he := h.advance hg hl hv ha (Finset.empty_subset (patch v))
        (Finset.erase_subset v V) (Finset.notMem_erase _ _) (by simp)
        (hx x z) (hx y z) hs
        (fun u hu hn _ => by rw [hd u hu hn]; exact P.toBlocks.write_agree v x y z)
        (fun a b _ _ => hzero a b)
      refine (ih _ (Finset.erase_ssubset hv) he).trans_eq ?_
      rw [Forest.weight_update,Tree.advance_weight,Finset.union_empty,add_zero]
    · intro z w
      have he := h.advance hg hl hv ha (Finset.singleton_subset_iff.mpr (center_patch v))
        (Finset.erase_subset v V) (Finset.notMem_erase _ _) (by simp)
        (hx x z) (hx y w) hs
        (fun u hu hn hm => (hm (Finset.mem_singleton.mpr (hd u hu hn))).elim)
        (fun a b _ _ => hzero a b)
      refine (ih _ (Finset.erase_ssubset hv) he).trans_eq ?_
      rw [Forest.weight_update,Tree.advance_weight,Finset.union_singleton,
        Finset.card_insert_of_notMem hclear,add_zero]
  · let U := V \ patch v
    have hu : U ⊆ V := Finset.sdiff_subset
    have ho : v ∉ U := fun h₁ => (Finset.mem_sdiff.mp h₁).2 (center_patch v)
    have hd : ∀ u ∈ V, u ∉ U → u ∈ patch v :=
      fun u h₁ h₂ => Classical.byContradiction fun hn =>
        h₂ (Finset.mem_sdiff.mpr ⟨h₁,hn⟩)
    have hs : U ⊂ V := ⟨hu,fun h₁ => ho (h₁ hv)⟩
    have hm : (T.marks ∪ patch v).card ≤ T.marks.card + 1000 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (patch_card v) _)
    refine P.bulk_price hf hg' hu hq hm ?_
    intro z w hz hw
    have hk {a b : Ω} (h₁ : P.toBlocks.fixed U a b) :
        P.score v a = P.score v b :=
      P.known v a b fun u hd' => h₁ u fun he =>
        (Finset.mem_sdiff.mp he).2 (mem_patch.mpr hd')
    have he := h.advance hg hl hv ha (Finset.Subset.refl (patch v)) hu ho
      (Finset.disjoint_left.mpr fun _ hu => (Finset.mem_sdiff.mp hu).2) hz hw hd
      (fun u hu hn hm => (hm (hd u hu hn)).elim) (t := P.score v z + P.score v w)
      (fun a b h₁ h₂ => by rw [hk h₁, hk h₂])
    refine (ih _ hs he).trans_eq ?_
    rw [Forest.weight_update,Tree.advance_weight]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe
end
