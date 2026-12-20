module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Rounds

/-! Each prescribed plane contains a normal on which the limiting
intersection has zero width. A finite stage lies in any open neighborhood
of that intersection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {E : Type} [NormedAddCommGroup E]
    {A : ℕ → Set E}

theorem nested_nonempty (ha : Antitone A) (hc : ∀ n, IsCompact (A n))
    (hn : ∀ n, (A n).Nonempty) : (⋂ n, A n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    (fun n => ha (Nat.le_succ n)) hn (hc 0) (fun n => (hc n).isClosed)

theorem nested_eventually (ha : Antitone A) (hc : ∀ n, IsCompact (A n))
    {U : Set E} (ho : IsOpen U) (hu : (⋂ n, A n) ⊆ U) : ∃ n, A n ⊆ U := by
  by_contra! h
  have hn (n : ℕ) : (A n ∩ Uᶜ).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (h n)
    exact ⟨x,hx,hx'⟩
  obtain ⟨x,hx⟩ := nested_nonempty (A := fun n => A n ∩ Uᶜ)
    (fun _ _ h => inter_subset_inter (ha h) Subset.rfl)
    (fun n => (hc n).inter_right ho.isClosed_compl) hn
  exact (mem_iInter.mp hx 0).2 (hu (mem_iInter.mpr fun n => (mem_iInter.mp hx n).1))

theorem nested_limit (ha : Antitone A) (hc : ∀ n, IsCompact (A n))
    {p : ℕ → E} (hp : ∀ n, p n ∈ A n) {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : E}
    (hx : Tendsto (p ∘ φ) atTop (𝓝 x)) : x ∈ ⋂ n, A n := by
  apply mem_iInter.mpr
  intro n
  apply (hc n).isClosed.mem_of_tendsto hx
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
  exact ha hk (hp _)

theorem narrow_constant [InnerProductSpace ℝ E] {r : Scale E} {P : Plane E}
    (ha : Antitone A) (hc : ∀ n, IsCompact (A n))
    (hn : ∀ n, Narrow r P (A n) (A (n+1))) :
    ∃ v ∈ P.normals, ∀ p ∈ ⋂ n, A n, ∀ q ∈ ⋂ n, A n, ⟪v,p⟫_ℝ = ⟪v,q⟫_ℝ := by
  choose u hu y hy hle using hn
  have hmem (n : ℕ) : (u n,y n) ∈ P.normals ×ˢ A 0 :=
    ⟨hu n,ha (Nat.zero_le _) (hy n)⟩
  obtain ⟨⟨v,x⟩,hvx,φ,hφ,ht⟩ := (P.compact.prod (hc 0)).tendsto_subseq hmem
  have hv : Tendsto (u ∘ φ) atTop (𝓝 v) := (continuous_fst.tendsto (v,x)).comp ht
  have hx : Tendsto (y ∘ φ) atTop (𝓝 x) := (continuous_snd.tendsto (v,x)).comp ht
  have hx' := nested_limit ha hc hy hφ hx
  have he (p) (hp : p ∈ ⋂ n, A n) (q) (hq : q ∈ ⋂ n, A n) :
      ⟪v,p⟫_ℝ ≤ (1-r.val)*⟪v,q⟫_ℝ + r.val*⟪v,x⟫_ℝ := by
    apply le_of_tendsto_of_tendsto (hv.inner tendsto_const_nhds)
      ((tendsto_const_nhds.mul (hv.inner tendsto_const_nhds)).add
        (tendsto_const_nhds.mul (hv.inner hx)))
    exact Eventually.of_forall fun k =>
      hle (φ k) p (mem_iInter.mp hp _) q (mem_iInter.mp hq _)
  have heq (p) (hp : p ∈ ⋂ n, A n) : ⟪v,p⟫_ℝ = ⟪v,x⟫_ℝ := by
    apply le_antisymm
    · linarith [he p hp x hx']
    · apply le_of_mul_le_mul_left _ (sub_pos.mpr r.small)
      linarith [he x hx' p hp]
  exact ⟨v,hvx.1,fun p hp q hq => (heq p hp).trans (heq q hq).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
