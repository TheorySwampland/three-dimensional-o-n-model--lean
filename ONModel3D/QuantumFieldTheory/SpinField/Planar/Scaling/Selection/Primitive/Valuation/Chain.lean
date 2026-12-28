module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Reduction

/-! Every jet satisfying the formal chain rule is determined by its
center and a finite velocity. These data also give a lift to a power
series ring, regardless of the residue field of the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation

open PowerSeries UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc

variable {ι K : Type} [Fintype ι] [Field K] {n : ℕ}

private def Velocity (v : ι → PowerSeries K) :
    (n : ℕ) → (MvPowerSeries ι ℂ →+* Jet K n) → Prop
  | 0, _ => True
  | n+1, φ => ∀ p, Gradient.Formula φ (fun i => reduction n (v i)) p

private theorem lower_velocity {φ : MvPowerSeries ι ℂ →+* Jet K (n+1)}
    {v : ι → PowerSeries K} (hv : Velocity v (n+1) φ) :
    Velocity v n ((Jet.project n).toRingHom.comp φ) := by
  cases n with
  | zero => trivial
  | succ n =>
    intro p
    change Jet.dot n (Jet.project (n+1) (φ p)) =
      ∑ i, Jet.project n (Jet.project (n+1) (φ (MvPowerSeries.pderiv i p))) * reduction n (v i)
    rw [dot_project,hv p,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul,project_reduction]

variable [CharZero K]

private theorem eq_expansion {ρ : MvPowerSeries ι ℂ →+* K} {v : ι → PowerSeries K}
    {φ : MvPowerSeries ι ℂ →+* Jet K n}
    (hc : ∀ p, Jet.constant K n (φ p) = ρ p) (hv : Velocity v n φ) :
    ∀ p, φ p = reduction n (expand ρ v p) := by
  induction n with
  | zero =>
    intro p
    rw [← Jet.zero_order (φ p),← Jet.zero_order (reduction 0 _),
      constant_reduction,constant_expand,hc]
  | succ n ih =>
    have hl (p : MvPowerSeries ι ℂ) :
        Jet.project n (φ p) = reduction n (expand ρ v p) := by
      apply ih _ (lower_velocity hv)
      intro q
      exact (Jet.constant_truncate (Nat.le_succ n) (φ q)).trans (hc q)
    intro p
    apply sub_eq_zero.mp
    apply Jet.constant_dot
    · rw [map_sub,constant_reduction,constant_expand,hc,sub_self]
    rw [map_sub,dot_reduction,derivative_expand,map_sum,hv p,sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul,hl]

theorem lift_chain_rule {φ : MvPowerSeries ι ℂ →+* Jet K n} (hc : ChainRule n φ) :
    ∃ (ρ : MvPowerSeries ι ℂ →+* K) (v : ι → PowerSeries K),
      ∀ p, φ p = reduction n (expand ρ v p) := by
  refine ⟨(Jet.constant K n).toRingHom.comp φ,?_⟩
  cases n with
  | zero => exact ⟨0,eq_expansion (fun _ => rfl) trivial⟩
  | succ n =>
    obtain ⟨w,hw⟩ := hc
    choose v hv using fun i => reduction_surjective n (w i)
    refine ⟨v,eq_expansion (fun _ => rfl) ?_⟩
    intro p
    show Gradient.Formula φ (fun i => reduction n (v i)) p
    rw [show (fun i => reduction n (v i)) = w from funext hv]
    exact hw p

theorem expansion_chain_rule (ρ : MvPowerSeries ι ℂ →+* K) (v : ι → PowerSeries K) (n : ℕ) :
    ChainRule n ((reduction n).comp (expansion ρ v)) := by
  cases n with
  | zero => trivial
  | succ n =>
    refine ⟨fun i => reduction n (v i),?_⟩
    intro p
    change Jet.dot n (reduction (n+1) (expand ρ v p)) = ∑ i,
      Jet.project n (reduction (n+1) (expand ρ v (MvPowerSeries.pderiv i p))) * reduction n (v i)
    rw [dot_reduction,derivative_expand,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul,project_reduction]

variable {F : ι → MvPowerSeries ι ℂ} {x : MvPowerSeries ι ℂ}

/-- Transverse tests can equivalently be performed on arbitrary formal
centers and arbitrary velocities, using the same order for all entries. -/
theorem mem_test_iff :
    x ∈ test F n ↔ ∀ (K : Type) [Field K] [CharZero K] (ρ : MvPowerSeries ι ℂ →+* K)
      (v : ι → PowerSeries K), (∀ i, ∀ j ≤ n, coeff j (expand ρ v (F i)) = 0) →
      ∀ j ≤ n, coeff j (expand ρ v x) = 0 := by
  constructor
  · intro hx K _ _ ρ v hf
    exact (reduction_zero _ _).mp (hx (PowerSeries K) K (expansion ρ v) (reduction n)
      (expansion_chain_rule ρ v n) (fun i => (reduction_zero _ _).mpr (hf i)))
  intro ht B _ _ _ K _ _ u φ hc hf
  obtain ⟨ρ,v,he⟩ := lift_chain_rule hc
  change (φ.comp u) x = 0
  rw [he,reduction_zero]
  refine ht K ρ v fun i => ?_
  rw [← reduction_zero,← he]
  exact hf i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation
end
