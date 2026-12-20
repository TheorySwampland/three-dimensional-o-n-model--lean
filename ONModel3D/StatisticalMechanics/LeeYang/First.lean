module

public import ONModel3D.StatisticalMechanics.LeeYang.Topology

/-! Exclude a first loss of strict hyperbolicity along the nonnegative time
axis, continuity/cone-heat.md, lines 49–58. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter MvPolynomial
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ℕ} {e : ι → ℝ} {F : ℝ → MvPolynomial ι ℝ}

theorem strict_of_no_first (hd : 0 < d) (hh : ∀ t, (F t).IsHomogeneous d)
    (hc : Continuous (fun p : ℝ × (ι → ℝ) => eval p.2 (F p.1)))
    (he : ∀ t, eval e (F t) ≠ 0) (hs : Strict (F 0) e)
    (hn : ∀ t : ℝ, 0 < t → (F t).HyperbolicAt e →
      (∀ᶠ u in 𝓝[<] t, Strict (F u) e) → Strict (F t) e)
    {τ : ℝ} (hτ : 0 ≤ τ) : Strict (F τ) e := by
  by_contra hbad
  let S := {t : ℝ | Strict (F t) e}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht =>
    eventually_strict (a := t) (v := fun _ => e) hd hh hc continuous_const ht
  have hk : IsCompact (Set.Icc 0 τ ∩ Sᶜ) := isCompact_Icc.inter_right ho.isClosed_compl
  obtain ⟨t, ht⟩ := hk.exists_isLeast ⟨τ, ⟨hτ, le_rfl⟩, hbad⟩
  have hpos : 0 < t := lt_of_le_of_ne ht.1.1.1 fun h => ht.1.2 (h ▸ hs)
  have hl : ∀ᶠ u in 𝓝[<] t, Strict (F u) e := by
    filter_upwards [(eventually_gt_nhds hpos).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hut
    change u < t at hut
    by_contra hu'
    exact hut.not_ge (ht.2 ⟨⟨hu.le, hut.le.trans ht.1.1.2⟩, hu'⟩)
  refine ht.1.2 (hn t hpos ?_ hl)
  exact hyperbolic_of_frequently (a := t) (v := fun _ => e) hh hc continuous_const (he t)
    ((hl.frequently.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.1)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
