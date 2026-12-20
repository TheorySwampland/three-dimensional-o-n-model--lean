module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.PairMatrix
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Integrated

/-! Contract only the internal wires. A coefficient on the remaining
site variables is the previous scalar readout with those variables
inserted in the site array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory

variable {ι : Type} [DecidableEq ι] {τ : ι ↪ ι} {W R B S : Finset ι} {f g : Poly ι}

theorem readout_zero (f g : Poly ι) (τ : ι ↪ ι) (hr : R ⊆ B) :
    readout τ R B f g 0 = ∑ t ∈ R.powerset, f ((R \ t).map τ) * g t := by
  rw [readout,← Finset.sum_subset (Finset.powerset_mono.mpr hr)]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.mem_powerset.mp ht),Finset.prod_empty,mul_one]
  · intro t _ ht
    obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp (mt Finset.mem_powerset.mpr ht)
    rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hi,hj⟩) rfl,mul_zero]

variable [Fintype ι]

def partialWire (τ : ι ↪ ι) (W R : Finset ι) (f g : Poly ι) : Poly ι :=
  mix (directions τ R) (tensor (W.map τ) f g)

theorem partialWire_entry (f g : Poly ι) (hr : R ⊆ W) (hb : W ⊆ B)
    (hd : Disjoint B (W.map τ)) (hs : S ⊆ W) (h : Disjoint S R) :
    partialWire τ W R f g (S.map τ) =
      readout τ R B (fun u => f (u ∪ S.map τ)) g 0 := by
  have hr' := hr.trans hb
  rw [readout_zero _ _ _ hr',partialWire,
    mix_wire _ (hd.mono hr' (Finset.map_subset_map.mpr hr))
      (hd.symm.mono (Finset.map_subset_map.mpr hs) hr') ((Finset.disjoint_map _).mpr h)]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hm : (R \ t).map τ ∪ S.map τ ⊆ W.map τ :=
    Finset.union_subset (Finset.map_subset_map.mpr (Finset.sdiff_subset.trans hr))
      (Finset.map_subset_map.mpr hs)
  rw [← Finset.union_assoc,tensor_at_union hm (hd.mono_left ((Finset.mem_powerset.mp ht).trans hr'))]

theorem partialWire_hess {d e : ℕ} (hd : Disjoint B (W.map τ))
    (hf : Regular d f) (hg : Regular e g) (hs : Supported (W.map τ) f) (ht : Supported B g)
    (he : d + e = R.card + 2) :
    OnePositive (hess (partialWire τ W R f g)) ∧ 0 ≤ partialWire τ W R f g := by
  have hw := hf.tensor hg hs (ht.mono (Finset.subset_compl_iff_disjoint_right.mpr hd))
  rw [he,← length_directions τ] at hw
  exact ⟨hw.mixed (directions_nonneg _ _),mix_nonneg hw.nonneg (directions_nonneg _ _)⟩

variable {κ Ω : Type} [Fintype κ] [MeasurableSpace Ω] {μ : Measure Ω}
    {U : κ → Finset ι}

theorem integral_partialWire (hw : R ⊆ W) (hb : W ⊆ Finset.univ.biUnion U)
    (hd : Disjoint (Finset.univ.biUnion U) (W.map τ)) (hs : S ⊆ W) (h : Disjoint S R)
    (hU : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (w : κ → Poly ι) (H : κ → Finset ι → Ω → ℂ) (f : Poly ι)
    (hi : ∀ s ⊆ Finset.univ.biUnion U, Integrable (fun ω => ∏ k, H k (s ∩ U k) ω) μ)
    (hm : ∀ s ⊆ Finset.univ.biUnion U, (∫ ω, ∏ k, H k (s ∩ U k) ω ∂μ) =
      f ((R \ s).map τ ∪ S.map τ)) :
    (∫ ω, ∏ k, factor R (U k) (w k) 0 (H k) ω ∂μ) =
      partialWire τ W R f (blocks U w Finset.univ) (S.map τ) := by
  rw [partialWire_entry _ _ hw hb hd hs h]
  exact integral_factor hU w _ H (fun u => f (u ∪ S.map τ)) hi hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
