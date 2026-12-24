module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Region
import Mathlib.Tactic.Linarith

/-! Resampling a smaller region leaves the law of the signs in a larger one
unchanged. The expectation of an increasing function increases with the
exterior signs, and with positive exterior signs it decreases when the region
grows, continuity/scalar-variance/signal.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {Λ Ω : Finset Site} {J : LatticeBond → ℝ} {g : Site → ℝ} {τ κ : Site → Bool}
  {F : (Site → Bool) → ℝ}

theorem sample_mono (hJ : ∀ e, 0 ≤ J e) (Λ : Finset Site) (g : Site → ℝ) (h : τ ≤ κ)
    (hF : Monotone F) : sample Λ J g τ F ≤ sample Λ J g κ F := by
  have hm (τ : Site → Bool) : Monotone fun b : ↥Λ → Bool => F (merge τ b) := by
    refine fun b c hbc => hF fun x => ?_
    by_cases hx : x ∈ Λ
    · rw [merge_in _ _ hx, merge_in _ _ hx]
      exact hbc _
    · rw [merge_out _ _ hx, merge_out _ _ hx]
  rw [sample_eq, sample_eq, div_le_div_iff₀ (partition_pos _ _ _ _) (partition_pos _ _ _ _)]
  refine (Sign.ordered_weighted_sums (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    (fun b c => ?_) (hm τ)).trans ?_
  · rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (energy_order hJ Λ h b c)
  · refine mul_le_mul_of_nonneg_right ?_ (partition_pos Λ J g τ).le
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hF fun x => ?_)
      (Real.exp_pos _).le
    by_cases hx : x ∈ Λ
    · rw [merge_in _ _ hx, merge_in _ _ hx]
    · rw [merge_out _ _ hx, merge_out _ _ hx]
      exact h x

/-- The energy of a region depends on the signs of the region and of its
neighbors. The rest of a larger energy does not see the smaller region. -/
theorem energy_split (h : Λ ⊆ Ω) (J : LatticeBond → ℝ) (g : Site → ℝ) {ω η : Site → Bool}
    (he : ∀ x ∉ Λ, ω x = η x) :
    energy Ω J g ω + energy Λ J g η = energy Ω J g η + energy Λ J g ω := by
  have hs : incidentBonds Λ ⊆ incidentBonds Ω := fun e he' =>
    mem_incident.mpr ((mem_incident.mp he').imp (@h _) (@h _))
  have h1 : (∑ e ∈ incidentBonds Ω \ incidentBonds Λ,
      J e * (sign (ω e.1) * sign (ω (target e)))) =
        ∑ e ∈ incidentBonds Ω \ incidentBonds Λ, J e * (sign (η e.1) * sign (η (target e))) := by
    refine Finset.sum_congr rfl fun e hm => ?_
    have hn := fun hi => (Finset.mem_sdiff.mp hm).2 (mem_incident.mpr hi)
    rw [he _ fun hi => hn (.inl hi), he _ fun hi => hn (.inr hi)]
  have h2 : (∑ x ∈ Ω \ Λ, g x * sign (ω x)) = ∑ x ∈ Ω \ Λ, g x * sign (η x) :=
    Finset.sum_congr rfl fun x hx => by rw [he x (Finset.mem_sdiff.mp hx).2]
  simp only [energy, ← Finset.sum_sdiff hs, ← Finset.sum_sdiff h, h1, h2]
  ring

theorem merge_merge (τ : Site → Bool) (b c : ↥Λ → Bool) :
    merge (merge τ b) c = merge τ c := by
  funext x
  by_cases hx : x ∈ Λ
  · rw [merge_in _ _ hx, merge_in _ _ hx]
  · rw [merge_out _ _ hx, merge_out _ _ hx, merge_out _ _ hx]

theorem partition_merge (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ)
    (τ : Site → Bool) (b : ↥Λ → Bool) :
    partition Λ J g (merge τ b) = partition Λ J g τ := by
  simp only [partition, merge_merge]

/-- Exchange the inner signs of a larger assignment with a smaller one. -/
def exchange (h : Λ ⊆ Ω) (p : (↥Ω → Bool) × (↥Λ → Bool)) : (↥Ω → Bool) × (↥Λ → Bool) :=
  (fun x => if hx : x.val ∈ Λ then p.2 ⟨x.val,hx⟩ else p.1 x, fun x => p.1 ⟨x.val, h x.property⟩)

theorem exchange_involutive (h : Λ ⊆ Ω) : Function.Involutive (exchange h) := by
  intro p
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · by_cases hx : x.val ∈ Λ <;> simp [exchange, hx]
  · simp [exchange]

theorem merge_exchange (h : Λ ⊆ Ω) (τ : Site → Bool) (p : (↥Ω → Bool) × (↥Λ → Bool)) :
    merge τ (exchange h p).1 = merge (merge τ p.1) p.2 := by
  funext x
  by_cases hx : x ∈ Λ
  · rw [merge_in _ _ (h hx), merge_in _ _ hx]
    exact dite_eq_left hx
  · rw [merge_out _ _ hx]
    by_cases ho : x ∈ Ω
    · rw [merge_in _ _ ho, merge_in _ _ ho]
      exact dite_eq_right hx
    · rw [merge_out _ _ ho, merge_out _ _ ho]

theorem sample_consistent (h : Λ ⊆ Ω) (J : LatticeBond → ℝ) (g : Site → ℝ) (τ : Site → Bool)
    (F : (Site → Bool) → ℝ) :
    sample Ω J g τ (fun ω => sample Λ J g ω F) = sample Ω J g τ F := by
  rw [sample_eq, sample_eq]
  refine congrArg (· / _) ?_
  let f (p : (↥Ω → Bool) × (↥Λ → Bool)) : ℝ := F (merge (merge τ p.1) p.2) *
    Real.exp (energy Λ J g (merge (merge τ p.1) p.2)) / partition Λ J g (merge τ p.1) *
      Real.exp (energy Ω J g (merge τ p.1))
  let k (p : (↥Ω → Bool) × (↥Λ → Bool)) : ℝ := F (merge τ p.1) *
    Real.exp (energy Ω J g (merge τ p.1)) * chance Λ J g (merge τ p.1) p.2
  have hfk (p : (↥Ω → Bool) × (↥Λ → Bool)) : f p = k (exchange h p) := by
    have h2 : merge (merge τ (exchange h p).1) (exchange h p).2 = merge τ p.1 := by
      have := merge_exchange h τ (exchange h p)
      rw [exchange_involutive h p] at this
      exact this.symm
    have hE := energy_split h J g (ω := merge (merge τ p.1) p.2) (η := merge τ p.1)
      fun x hx => merge_out _ _ hx
    unfold f k
    rw [chance, h2, merge_exchange, partition_merge]
    rw [mul_div_assoc', mul_assoc (F _), ← Real.exp_add, hE, add_comm, Real.exp_add]
    ring
  calc
    _ = ∑ p, f p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sample_eq, Finset.sum_div, Finset.sum_mul]
    _ = ∑ p, k p := by
      simp only [hfk]
      exact Fintype.sum_bijective _ (exchange_involutive h).bijective _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      let w := F (merge τ c) * Real.exp (energy Ω J g (merge τ c))
      change (∑ y, w * chance Λ J g (merge τ c) y) = w
      rw [← Finset.mul_sum, sum_chance, mul_one]

/-- With positive exterior signs the expectation of an increasing function
decreases when the region grows. -/
theorem plus_antitone (hJ : ∀ e, 0 ≤ J e) (g : Site → ℝ) (hF : Monotone F) (h : Λ ⊆ Ω) :
    plus Ω J g F ≤ plus Λ J g F := by
  rw [plus, ← sample_consistent h]
  refine (average_mono (fun b => (chance_pos _ _ _ _ b).le)
    fun b => sample_mono hJ Λ g (fun x => Bool.le_true _) hF).trans_eq ?_
  exact average_const (sum_chance _ _ _ _) _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
