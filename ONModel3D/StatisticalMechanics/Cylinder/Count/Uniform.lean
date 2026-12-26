module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Moment

/-! The cutoff width is common to all moment orders needed by the two polynomial tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Filter

variable {N : ℕ+} {β ρ D A ε : ℝ} {lead : ℕ+ → ℝ}

theorem all_le (K : ℕ)
    (Q : ℕ → ℕ+ → (d : ℕ+) → Action N d → ℝ → Option Momentum → Prop)
    (h : ∀ k ≤ K, Uniformly N D (Q k)) :
    Uniformly N D (fun L d R c p => ∀ k ≤ K, Q k L d R c p) := by
  let H (k : ℕ) (L : ℕ+) := Even L.val →
    ∀ (d : ℕ+) (R : Action N d), IsType R → DegreeLE R (D * Real.sqrt L.val) →
      ∀ c : ℝ, HasCasimir R c → ∀ p, Admissible L p → Q k L d R c p
  have hH : ∀ᶠ L in atTop, ∀ k ∈ Finset.range (K+1), H k L :=
    (Finset.eventually_all _).mpr fun k hk => h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  exact hH.mono fun L hL he d R hR hdeg c hc p hp k hk =>
    hL k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) he d R hR hdeg c hc p hp

theorem uniform_moments (hshift : Uniformly N D (fun L _ _ c _ => shift ρ c L ≤ A))
    (htrace : ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε →
      Uniformly N D (fun L _ R c p => TraceEstimate β ρ (lead L) c L R p r ε))
    (K : ℕ) (hε : 0 < ε) :
    Uniformly N D (fun L _ R c p => ∀ k ≤ K,
      |(actual β ρ (lead L) c L R p).moment k - (model R p).moment k| ≤ ε) := by
  refine all_le K (fun k L _ R c p =>
    |(actual β ρ (lead L) c L R p).moment k - (model R p).moment k| ≤ ε) ?_
  intro k _
  have ht := htrace (k+1) (Nat.succ_pos _) (ε / Real.exp (((k+1 : ℕ) : ℝ) * A))
    (div_pos hε (Real.exp_pos _))
  unfold Uniformly at hshift ht ⊢
  filter_upwards [hshift,ht] with L hs h he d R hR hdeg c hc p hp
  exact moment_le (hs he d R hR hdeg c hc p hp) hε (h he d R hR hdeg c hc p hp)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
