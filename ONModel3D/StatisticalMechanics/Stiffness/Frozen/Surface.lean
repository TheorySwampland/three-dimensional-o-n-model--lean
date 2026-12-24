module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Order
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A change of the exterior signs multiplies the interior probabilities by
at most a factor exponential in the number of crossing bonds. In a cube this
number is bounded by its outer shell, continuity/resample.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {Λ Ω : Finset Site} {J : LatticeBond → ℝ} {g : Site → ℝ} {τ κ : Site → Bool}
  {F : (Site → Bool) → ℝ} {B : ℝ}

/-- The bonds with exactly one end in the region. -/
def crossing (Λ : Finset Site) : Finset LatticeBond :=
  (incidentBonds Λ).filter fun e => e.1 ∉ Λ ∨ target e ∉ Λ

theorem energy_sub_le (hJ : ∀ e, |J e| ≤ B) (Λ : Finset Site) (g : Site → ℝ)
    {ω η : Site → Bool} (h : ∀ x ∈ Λ, ω x = η x) :
    energy Λ J g ω ≤ 2 * B * (crossing Λ).card + energy Λ J g η := by
  have h1 : (∑ x ∈ Λ, g x * sign (ω x)) = ∑ x ∈ Λ, g x * sign (η x) :=
    Finset.sum_congr rfl fun x hx => by rw [h x hx]
  have h2 : (∑ e ∈ incidentBonds Λ, J e * (sign (ω e.1) * sign (ω (target e)))) -
      (∑ e ∈ incidentBonds Λ, J e * (sign (η e.1) * sign (η (target e)))) ≤
        2 * B * (crossing Λ).card := by
    rw [← Finset.sum_sub_distrib, mul_comm (2*B), ← nsmul_eq_mul, ← Finset.sum_const, crossing,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun e _ => ?_
    split
    next =>
      have hs (ω : Site → Bool) : |J e * (sign (ω e.1) * sign (ω (target e)))| ≤ B := by
        rw [abs_mul, abs_mul, sign_abs, sign_abs, one_mul, mul_one]
        exact hJ e
      linarith only [(abs_le.mp (hs ω)).2, (abs_le.mp (hs η)).1]
    next hn =>
      push Not at hn
      rw [h _ hn.1, h _ hn.2, sub_self]
  unfold energy
  rw [h1]
  linarith only [h2]

theorem sample_le_surface (hJ : ∀ e, |J e| ≤ B) (Λ : Finset Site) (g : Site → ℝ)
    (τ κ : Site → Bool) (hF : ∀ ω, 0 ≤ F ω) (hd : ∀ ω η, (∀ x ∈ Λ, ω x = η x) → F ω = F η) :
    sample Λ J g τ F ≤ Real.exp (4 * B * (crossing Λ).card) * sample Λ J g κ F := by
  let a := 2 * B * (crossing Λ).card
  have hm (τ κ : Site → Bool) (b : ↥Λ → Bool) (x : Site) (hx : x ∈ Λ) :
      merge τ b x = merge κ b x := by rw [merge_in _ _ hx, merge_in _ _ hx]
  have hw (τ κ : Site → Bool) (b : ↥Λ → Bool) : Real.exp (energy Λ J g (merge τ b)) ≤
      Real.exp a * Real.exp (energy Λ J g (merge κ b)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (energy_sub_le hJ Λ g (hm τ κ b))
  have hz : partition Λ J g κ ≤ Real.exp a * partition Λ J g τ := by
    rw [partition, partition, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hw κ τ b
  rw [sample_eq, sample_eq, ← mul_div_assoc,
    div_le_div_iff₀ (partition_pos _ _ _ _) (partition_pos _ _ _ _)]
  have hn : (∑ b : ↥Λ → Bool, F (merge τ b) * Real.exp (energy Λ J g (merge τ b))) ≤
      Real.exp a * ∑ b : ↥Λ → Bool, F (merge κ b) * Real.exp (energy Λ J g (merge κ b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [hd _ _ (hm τ κ b), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hw τ κ b) (hF _)
  have hp : 0 ≤ ∑ b : ↥Λ → Bool, F (merge κ b) * Real.exp (energy Λ J g (merge κ b)) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hF _) (Real.exp_pos _).le
  refine (mul_le_mul hn hz (partition_pos _ _ _ _).le
    (mul_nonneg (Real.exp_pos _).le hp)).trans_eq ?_
  rw [show 4 * B * ((crossing Λ).card : ℝ) = a + a by unfold a; ring, Real.exp_add]
  ring

/-- The positive-boundary law of a larger region, seen in a smaller one. -/
theorem plus_le_surface (h : Λ ⊆ Ω) (hJ : ∀ e, |J e| ≤ B) (g : Site → ℝ) (κ : Site → Bool)
    (hF : ∀ ω, 0 ≤ F ω) (hd : ∀ ω η, (∀ x ∈ Λ, ω x = η x) → F ω = F η) :
    plus Ω J g F ≤ Real.exp (4 * B * (crossing Λ).card) * sample Λ J g κ F := by
  rw [plus, ← sample_consistent h]
  exact (average_mono (fun b => (chance_pos _ _ _ _ b).le)
    fun b => sample_le_surface hJ Λ g _ κ hF hd).trans_eq
      (average_const (sum_chance _ _ _ _) _)

theorem crossing_box (r : ℕ) :
    (crossing (box (r+1))).card ≤ 6 * (box (r+1) \ box r).card := by
  let S := box (r+1) \ box r
  have hs : crossing (box (r+1)) ⊆ incidentBonds S := by
    intro e he
    obtain ⟨hi, ho⟩ := Finset.mem_filter.mp he
    have hn (x : Site) (i : Fin 3) (hx : x ∈ box r) :
        x + Pi.single i 1 ∈ box (r+1) ∧ x - Pi.single i 1 ∈ box (r+1) :=
      Pressure.step_mem_box_succ hx i
    refine mem_incident.mpr ?_
    rcases mem_incident.mp hi with h | h
    · refine .inl (Finset.mem_sdiff.mpr ⟨h, fun hr => ?_⟩)
      exact ho.elim (fun h' => h' h) fun h' => h' (hn _ e.2 hr).1
    · refine .inr (Finset.mem_sdiff.mpr ⟨h, fun hr => ?_⟩)
      refine ho.elim (fun h' => h' ?_) fun h' => h' h
      have := (hn _ e.2 hr).2
      rwa [target, add_sub_cancel_right] at this
  exact (Finset.card_le_card hs).trans (XY.Current.Label.card_incident_le S)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
