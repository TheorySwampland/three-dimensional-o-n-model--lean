module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Planar
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Stable
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Point
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Common
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Result

/-! The two susceptibility thresholds and the boundary states.
The comparison with the onset of magnetization is one-sided. See
continuity/star.md (2), continuity/boundary.md and os/vector/endpoint.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter
open scoped Topology

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

open Critical

theorem threshold_chain (hN : 2 ≤ N.val) :
    (N:ℝ)/6 < (N:ℝ)/(6-(N:ℝ)/(N+2)) ∧
    (N:ℝ)/(6-(N:ℝ)/(N+2)) < betaStar N ∧
    betaStar N ≤ criticalBeta N ∧ criticalBeta N ≤ 1.517281/6 * (N:ℝ) :=
  ⟨sixth_lt_cutoff N.property,lower hN,betaStar_le_critical hN,Walk.criticalBeta_le N⟩

theorem planar_threshold :
    (4:ℝ)/11 < betaChi ∧ betaStar 2 = betaChi ∧ betaChi ≤ criticalBeta 2 ∧
    unbounded 2 = Set.Ici betaChi ∧ freeDivergence = Set.Ici betaChi :=
  ⟨planar_lower,betaStar_eq_betaChi,betaChi_le_critical,
    freeDivergence_eq.symm.trans freeDivergence_eq_Ici,freeDivergence_eq_Ici⟩

theorem subcritical_decay (hN : 2 ≤ N.val) (hb : 0 < β) (hl : β < betaStar N)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a : ι → Side}
    (ht : Tendsto t l (𝓝 β)) (ha : Tendsto (fun i => (a i).val) l atTop) :
    ∃ (r : ℕ) (θ : ℝ), 0 ≤ θ ∧ θ < 1 ∧
      (∀ m : ℕ, ∀ x ∉ box (m*(r+1)), spinTwoPoint (isotropicState N β) x ≤ θ^m) ∧
      ∀ᶠ k in l, ∀ m : ℕ, ∀ y ∈ outside (a k) (m*(r+1)),
        pair N (t k) (project (a k)) 0 y ≤ θ^m := by
  obtain ⟨_,_,hij⟩ := distinct_axes hN
  have hg := isotropic_bound hN hb
  obtain ⟨r,θ,hθ,he,hr,hp⟩ := stable_cut hij hb ht ha (periodic_limit hN hb ht ha)
    hg.nonneg (summable_of_lt hN hb hl)
  exact ⟨r,θ,hθ,he,fun m _ hx => (hg.block_decay hb.le r m hx).trans
    (pow_le_pow_left₀ (Cut.ratio_nonneg hb.le hg.nonneg _) hr _),hp⟩

/-- The same state witnesses uniqueness among stationary Gibbs states,
purity in the full Gibbs simplex and all bounds on the dot-product kernel. -/
structure BoundaryState (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  pos : 0 < β
  zero : spontaneousMagnetization N β = 0
  stationary : IsTranslationInvariant ν
  gibbs : IsGibbsState β ν
  isotropic : IsIsotropic ν
  pure : IsPureGibbsState β ν
  unique : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant μ →
    IsGibbsState β μ → μ = ν
  point : ∀ x, 0 ≤ spinTwoPoint ν x ∧ spinTwoPoint ν x ≤ 375 / (1 + dist x 0)
  divergent : ¬ Summable (spinTwoPoint ν)
  linear : ∀ R : ℕ, (N:ℝ)/(12 * Real.exp 2 * β) * R ≤ susceptibility ν R
  scale : ∀ n m : ℕ, 0 < n → n ≤ m →
    susceptibility ν m / (m:ℝ)^2 ≤ slidingConstant * (susceptibility ν n / (n:ℝ)^2)

theorem boundary_state (hN : 2 ≤ N.val) (h : β ∈ unbounded N)
    (hm : spontaneousMagnetization N β = 0) : BoundaryState β (isotropicState N β) := by
  obtain ⟨hb,hs⟩ := (unbounded_iff hN).mp h
  obtain ⟨ht,hg,ho⟩ := isotropicState_spec N β
  obtain ⟨hr,hσ,hp⟩ := signed_input hb hm ht hg
  exact ⟨hb,hm,ht,hg,ho,(zeroPhase_all N β hb hm).2,
    fun _ => stationary_eq_isotropic_of_zero hb hm,fun x =>
      ⟨hp.twoPoint_nonneg x,(le_abs_self _).trans (point_bound hr hσ x)⟩,hs,
    (isotropic_bound hN hb).linear hb hs,fun _ _ => window_bound hb hm ht hg⟩

theorem state_at_star (hN : 2 ≤ N.val) :
    BoundaryState (betaStar N) (isotropicState N (betaStar N)) :=
  boundary_state hN (betaStar_mem hN)
    (zero_of_le_critical_of_two_le hN (betaStar_pos hN) (betaStar_le_critical hN))

theorem state_at_frontier (hN : 2 ≤ N.val) (h : β ∈ frontier (ordered N)) :
    BoundaryState β (isotropicState N β) :=
  boundary_state hN (closure_subset hN h.1) (frontier_phase hN h).1

theorem state_at_chi : BoundaryState betaChi (XY.freeState betaChi) := by
  rw [XY.freeState_eq_isotropic betaChi_pos.le (uniqueIsotropic_two betaChi_pos),
    ← betaStar_eq_betaChi]
  exact state_at_star (by decide)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
