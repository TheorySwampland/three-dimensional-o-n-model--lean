module

public import ONModel3D.StatisticalMechanics.CenterKernel.Slab

/-! The common cut of the two columns, center-kernel/durable.md, lines 3–23
and center-kernel/latent.md, lines 3–27. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open PhaseDiagram LayerChain

variable {k : Fin 3} {L j : ℕ} {m : Mode} {U V : Finset Site}

private theorem endpoints (hj : 1 ≤ j)
    (hu : ∀ x ∈ U, -(L : ℤ) ≤ x k ∧ foot k x ∈ face k L) {e : LatticeBond}
    (he : e ∈ bridges (region k L m j) U) :
    e.2 = k ∧ inside (region k L m j) e ∈ skin k L m j ∧
      outside (region k L m j) e ∈ skin k L m (j+1) ∧
      (inside (region k L m j) e k = j ↔ e.1 ∈ region k L m j) ∧
      (outside (region k L m j) e k = (j : ℤ)+1 ↔ e.1 ∈ region k L m j) := by
  obtain ⟨⟨hx, hy⟩, hb⟩ := mem_bridges.mp he
  obtain ⟨hl, hf⟩ := hu _ hx
  obtain ⟨hl', hf'⟩ := hu _ hy
  have hk : e.2 = k := by
    by_contra hn
    have ht : target e k = e.1 k := by simp [target, Ne.symm hn]
    simp only [region, mem_slab, hf, hf', ht, and_true] at hb
    tauto
  have ht : target e k = e.1 k + 1 := by simp [target, hk]
  refine ⟨hk, ?_⟩
  rcases hb with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp only [inside, outside, ite_eq_left ha]
    cases m <;> simp only [skin, Finset.mem_sdiff, region, mem_slab, lower, hf, hf',
      and_true] at ha hb ⊢ <;> omega
  · simp only [inside, outside, ite_eq_right ha]
    cases m <;> simp only [skin, Finset.mem_sdiff, region, mem_slab, lower, hf, hf',
      and_true] at ha hb ⊢ <;> omega

private theorem bridge_subset (hj : 1 ≤ j)
    (hu : ∀ x ∈ U, -(L : ℤ) ≤ x k ∧ foot k x ∈ face k L)
    (hv : region k L m (j+1) ⊆ V) :
    bridges (region k L m j) U ⊆ bridges (region k L m j) V := by
  intro e he
  obtain ⟨_, hs, ht, _⟩ := endpoints hj hu he
  have hx := hv (region_mono _ _ _ (Nat.le_succ j) (skin_subset _ _ _ _ hs))
  have hy := hv (skin_subset _ _ _ _ ht)
  refine mem_bridges.mpr ⟨?_, (mem_bridges.mp he).2⟩
  unfold inside at hx
  unfold outside at hy
  by_cases ha : e.1 ∈ region k L m j
  · simp only [ite_eq_left ha] at hx hy
    exact ⟨hx, hy⟩
  · simp only [ite_eq_right ha] at hx hy
    exact ⟨hy, hx⟩

private theorem endpoint_inj {D : Finset Site} {e f : LatticeBond}
    (he : e.2 = k) (hf : f.2 = k) (hs : e.1 ∈ D ↔ f.1 ∈ D) :
    (inside D e = inside D f → e = f) ∧ (outside D e = outside D f → e = f) := by
  have hd : e.2 = f.2 := he.trans hf.symm
  have h₁ (h : e.1 = f.1) : e = f := Prod.ext h hd
  have h₂ (h : target e = target f) : e = f := by
    rw [target, target, hd] at h
    exact h₁ (add_right_cancel h)
  unfold inside outside
  by_cases hu : e.1 ∈ D
  · simp only [ite_eq_left hu, ite_eq_left (hs.mp hu)]
    exact ⟨h₁, h₂⟩
  · simp only [ite_eq_right hu, ite_eq_right (mt hs.mpr hu)]
    exact ⟨h₂, h₁⟩

theorem columns_cut (k : Fin 3) (L : ℕ) (m : Mode) {j : ℕ} (hj : 1 ≤ j)
    (hl : j + 1 ≤ L) :
    Cut (region k L m j) (skin k L m j) (skin k L m (j+1)) (first k L) (other k L m) := by
  have hf (x) (hx : x ∈ first k L) : -(L : ℤ) ≤ x k ∧ foot k x ∈ face k L := by
    obtain ⟨ha, _, hb⟩ := mem_slab.mp hx
    exact ⟨ha, hb⟩
  have ho (x) (hx : x ∈ other k L m) : -(L : ℤ) ≤ x k ∧ foot k x ∈ face k L := by
    obtain ⟨ha, _, hb⟩ := mem_slab.mp hx
    refine ⟨?_, hb⟩
    cases m <;> simp only at ha <;> omega
  have hf' : region k L m (j+1) ⊆ first k L := by
    intro x hx
    obtain ⟨ha, hb, hc⟩ := mem_slab.mp hx
    refine mem_slab.mpr ⟨?_, by omega, hc⟩
    cases m <;> simp only [lower] at ha <;> omega
  have ho' : region k L m (j+1) ⊆ other k L m := by
    intro x hx
    obtain ⟨ha, hb, hc⟩ := mem_slab.mp hx
    refine mem_slab.mpr ⟨?_, by omega, hc⟩
    cases m <;> simp only [lower] at ha ⊢ <;> omega
  have hm := region_mono k L m (Nat.le_succ j)
  refine ⟨skin_subset _ _ _ _, hm.trans hf', hm.trans ho',
    Finset.Subset.antisymm (bridge_subset hj hf ho') (bridge_subset hj ho hf'),
    fun _ he => (endpoints hj hf he).2.1, fun _ he => (endpoints hj hf he).2.2.1, ?_, ?_⟩
  · intro e he f hf₁ h
    obtain ⟨he', _, _, heq, _⟩ := endpoints hj hf he
    obtain ⟨hf', _, _, hfq, _⟩ := endpoints hj hf hf₁
    rw [h] at heq
    exact (endpoint_inj he' hf' (heq.symm.trans hfq)).1 h
  · intro e he f hf₁ h
    obtain ⟨he', _, _, _, heq⟩ := endpoints hj hf he
    obtain ⟨hf', _, _, _, hfq⟩ := endpoints hj hf hf₁
    rw [h] at heq
    exact (endpoint_inj he' hf' (heq.symm.trans hfq)).2 h

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
