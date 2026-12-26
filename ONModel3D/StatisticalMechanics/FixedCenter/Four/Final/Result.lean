module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Final.Gain

/-! Apply the graph comparison to the reversed pair of planes.
The pressure input is uniform in both pairs, so no cutoff depends
on the chosen coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Final

open Filter MeasureTheory LeeYang PhaseDiagram
open Four.Stream (Graph)
open Large (prismMap uniform side torusGain)
open Moderate.Coupling (Distinct)
open Five.Closure (p slack scale)
open Five.Exchange (Cost)
open scoped Topology

variable {N : ℕ+} {a b c d i j : Fin N} {β t Δ : ℝ} {m n M l : ℕ}

theorem card_edge (n M : ℕ) [NeZero n] [NeZero M] :
    Fintype.card (Prism.Edge n M) = 3 * Fintype.card (Five.Prism.Site n M) := by
  simp only [Prism.Edge, Fintype.card_prod, Fintype.card_fin, mul_comm]

theorem pair_mono {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {D B B' : ℝ} {A : Cost N D} {u v : E → V} {J s : E → ℝ}
    (h : Exchange.Pair A u v J s l t B a b c d) (hb : B ≤ B') :
    Exchange.Pair A u v J s l t B' a b c d :=
  h.trans (add_le_add le_rfl hb)

theorem Local.transfers {A : Cost N (6*β)} (h : Local A)
    (hN : 8 ≤ N.val) (hβ : 0 < β) (hp : Four.PressureBound β i j) (hij : i ≠ j) :
    Exchange.Transfers β i j A := by
  obtain ⟨W, hW, hr⟩ := Prism.eventually_ready hN hβ hp hij
  obtain ⟨U, hU, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  obtain ⟨T, hT, C, hC, hf⟩ := h W hW
  refine ⟨C, hC, min U (min T 1), lt_min hU (lt_min hT one_pos), ?_⟩
  intro t ht htt l hl
  obtain ⟨htu, htt⟩ := lt_min_iff.mp htt
  obtain ⟨htt, ht1⟩ := lt_min_iff.mp htt
  have hs : ∀ᶠ k in atTop, 2 ≤ side k := Large.tendsto_side.eventually (eventually_ge_atTop 2)
  have hw := hu (show t ∈ Set.Ioo 0 U from ⟨ht, htu⟩)
  filter_upwards [hs, hw] with k hk hw
  filter_upwards [hs, hw] with r hr hw
  dsimp only
  intro a b c d hd
  have hd' : Distinct c d a b :=
    ⟨hd.cd, hd.ab, hd.ac.symm, hd.bc.symm, hd.ad.symm, hd.bd.symm⟩
  have he : Even (side r) := ⟨r.factorial, two_mul _⟩
  have hx := hf t ht htt l hl (Prism.graph hβ hd' (side r) (side k)) (fun e => t * uniform e)
    rfl (Prism.degree hβ hd') (card_edge _ _) (Five.Exchange.network hβ hr hk)
    (Prism.twist ht.le)
    (fun _ _ hΔ hb hm => Prism.control hβ hd' he ht.le ht1.le hΔ hb hm) (hw _ _ _ _ hd')
  refine pair_mono hx ?_
  rw [Prism.card_site]
  exact add_le_add (mul_le_mul_of_nonneg_left (gain_le hβ hd' hij l t)
    (by norm_num [slack])) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Final
end
