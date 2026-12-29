module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Tip.Count

/-! Apply the two-tip bound before taking the volume limit. The
complementary regions vary with the volume, while all terms in the
resulting gain are measured on fixed windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial.Tip

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open UniqueCFT.Entropy.Half
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M C d K L : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {F : Finset ℂ} {A V E P Q : Set ℂ}

theorem separated (h : Tube.Box S U R) (hs : SiteBound S M) (hw : Tube.Box.Bound U R ω C d)
    (hc : 0 ≤ C) (hk : 1 ≤ K) (hl : 0 < L) (hf : Panel.MeshAt K F)
    (hp : Bornology.IsBounded P) (ht : Panel.Separated K L P Q) :
    ∀ᶠ n in atTop, ∀ B ⊆ U n, Disjoint (sites ω P) B → (∀ i ∈ B, position ω i ∈ Q) →
      info (R n) ∅ (sites ω P) B ≤ price F M C K d * (1 + log (2 + L)) := by
  obtain ⟨T,ht,hj⟩ := ht
  filter_upwards [tips h hs hw hc hk hl hf ht (sites ω P)] with n hn B hb hd hq
  refine hn B hb hd fun i hi => ?_
  obtain ⟨t,hu,h₁,h₂⟩ := hj _ ((mem_sites hp).mp hi)
  exact ⟨t,hu,h₁,fun j hj => h₂ _ (hq j hj)⟩

theorem frame (h : Tube.Box S U R) (hs : SiteBound S M) (hw : Tube.Box.Bound U R ω C d)
    (hc : 0 ≤ C) (hk : 1 ≤ K) (hl : 0 < L) (hf : Panel.MeshAt K F)
    (g : Panel.Frame K L A V E) :
    gain S (sites ω A) (sites ω V) (sites ω E) ≤
      2 * price F M C K d * (1 + log (2 + L)) := by
  obtain ⟨P,H,ha,hp,hh,hdis,h₁,h₂⟩ := g.slit
  have hP := g.region.bounded.subset hp
  have hH := g.region.bounded.subset hh
  have h₃ := sites_mono hP ha ω
  have h₄ := sites_mono g.region.bounded hp ω
  have h₅ := sites_mono g.region.bounded hh ω
  have h₆ := sites_mono g.outer.bounded g.thick ω
  have h₇ : Disjoint (sites ω P) (sites ω H) := Finset.disjoint_left.mpr
    fun _ hi hj => Set.disjoint_left.mp hdis ((mem_sites hP).mp hi) ((mem_sites hH).mp hj)
  apply le_of_tendsto (((h.read _).sub (h.read _)).add ((h.read _).sub (h.read _)))
  filter_upwards [h.finite,h.grow.eventually_ge_atTop (sites ω E),
    separated h hs hw hc hk hl hf hP h₁,separated h hs hw hc hk hl hf hH h₂] with n hn hE hu hv
  let Q := sites ω V \ (sites ω P ∪ sites ω H) ∪ (U n \ sites ω E)
  have hV := h₆.trans hE
  have hQ : Q ⊆ U n := Finset.union_subset (Finset.sdiff_subset.trans hV) Finset.sdiff_subset
  have hPQ : Disjoint (sites ω P) Q := Finset.disjoint_union_right.mpr
    ⟨disjoint_sdiff_self_right.mono_left Finset.subset_union_left,
      disjoint_sdiff_self_right.mono_left (h₄.trans h₆)⟩
  have hq (i) (hi : i ∈ Q) : position ω i ∈ (V \ (P ∪ H) ∪ Eᶜ) := by
    simpa only [Finset.mem_union,Finset.mem_sdiff,mem_sites g.region.bounded,mem_sites hP,
      mem_sites hH,mem_sites g.outer.bounded,mem_union,Set.mem_sdiff,mem_compl_iff]
      using (Finset.mem_union.mp hi).imp_right (fun h => (Finset.mem_sdiff.mp h).2)
  have hx := hu Q hQ hPQ hq
  have hy := hv (U n \ sites ω V) Finset.sdiff_subset
    (disjoint_sdiff_self_right.mono_left h₅)
    (fun _ hi hw => (Finset.mem_sdiff.mp hi).2 ((mem_sites g.region.bounded).mpr hw))
  have hpur : PureOn (R n ∅) (U n) := by
    simpa only [Finset.sdiff_empty] using hn.pure ∅ (Finset.empty_subset _)
  have hj := excision (hn.submodular ∅ (Finset.empty_subset _)) hpur h₃ h₄ h₅ h₆ hE h₇
  rw [mul_assoc,two_mul]
  exact hj.trans (add_le_add hx hy)

theorem average (g : Panel.Frame K L A V E) (h : ∀ᵐ ω ∂Sweep.law,
    gain S (sites ω A) (sites ω V) (sites ω E) ≤ C) : Panel.price S A V E ≤ C := by
  have ha := g.region.sdiff g.active
  have hb := g.outer.sdiff ha
  have hc := g.outer.sdiff g.region
  have hv := integrable_sites S g.region
  have hi := integrable_sites S ha
  have hj := integrable_sites S hb
  have hk := integrable_sites S hc
  rw [Panel.price,Sweep.average,Sweep.average,Sweep.average,Sweep.average,
    ← integral_sub hv hi,← integral_sub hj hk]
  erw [←integral_add (hv.sub hi) (hj.sub hk)]
  refine (integral_mono_ae ((hv.sub hi).add (hj.sub hk)) (integrable_const C) ?_).trans_eq
    (by simp)
  filter_upwards [h] with ω hω
  simpa only [gain,Pi.add_apply,Pi.sub_apply,sites_sdiff g.outer.bounded ha.bounded,
    sites_sdiff g.region.bounded g.active.bounded,sites_sdiff g.outer.bounded g.region.bounded]
    using hω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial.Tip
