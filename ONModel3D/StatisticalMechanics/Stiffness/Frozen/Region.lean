module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Lattice
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Overlap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.SignOrder
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signs in a finite lattice region with prescribed exterior signs, bond
strengths and site fields. Increasing functions are positively correlated, and
their expectation increases with the exterior signs,
continuity/scalar-variance/signal.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign boltzmann numerator monomial_zero)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {Λ Ω : Finset Site} {J : LatticeBond → ℝ} {g : Site → ℝ} {τ κ : Site → Bool}

/-- Fill a region with the interior signs `b` and keep the exterior signs `τ`. -/
def merge (τ : Site → Bool) (b : ↥Λ → Bool) : Site → Bool :=
  fun x => if h : x ∈ Λ then b ⟨x,h⟩ else τ x

theorem merge_in (τ : Site → Bool) (b : ↥Λ → Bool) {x : Site} (h : x ∈ Λ) :
    merge τ b x = b ⟨x,h⟩ := dite_eq_left h

theorem merge_out (τ : Site → Bool) (b : ↥Λ → Bool) {x : Site} (h : x ∉ Λ) :
    merge τ b x = τ x := dite_eq_right h

/-- The bonds touching the region and the fields in it. -/
def energy (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (ω : Site → Bool) : ℝ :=
  (∑ e ∈ incidentBonds Λ, J e * (sign (ω e.1) * sign (ω (target e)))) +
    ∑ x ∈ Λ, g x * sign (ω x)

/-- The partition function with exterior signs `τ`. -/
def partition (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (τ : Site → Bool) : ℝ :=
  ∑ b : ↥Λ → Bool, Real.exp (energy Λ J g (merge τ b))

/-- The probability of the interior signs. -/
def chance (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (τ : Site → Bool)
    (b : ↥Λ → Bool) : ℝ := Real.exp (energy Λ J g (merge τ b)) / partition Λ J g τ

/-- The conditional expectation with exterior signs `τ`. -/
def sample (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (τ : Site → Bool)
    (F : (Site → Bool) → ℝ) : ℝ := average (chance Λ J g τ) fun b => F (merge τ b)

/-- The expectation with all exterior signs positive. -/
def plus (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (F : (Site → Bool) → ℝ) : ℝ :=
  sample Λ J g (fun _ => true) F

theorem partition_pos (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (τ : Site → Bool) :
    0 < partition Λ J g τ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem chance_pos (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (τ : Site → Bool)
    (b : ↥Λ → Bool) : 0 < chance Λ J g τ b := div_pos (Real.exp_pos _) (partition_pos _ _ _ _)

theorem sum_chance (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (τ : Site → Bool) :
    ∑ b, chance Λ J g τ b = 1 := by
  simp only [chance, ← Finset.sum_div]
  exact div_self (partition_pos _ _ _ _).ne'

theorem sample_eq (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) (τ : Site → Bool)
    (F : (Site → Bool) → ℝ) : sample Λ J g τ F =
      (∑ b : ↥Λ → Bool, F (merge τ b) * Real.exp (energy Λ J g (merge τ b))) /
        partition Λ J g τ := by
  rw [sample, average, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => (mul_div_assoc _ _ _).symm

theorem sign_mono : Monotone sign := by
  intro a b h
  cases a <;> cases b <;> first | exact le_rfl | exact absurd h (by decide) | norm_num [sign]

theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

/-- The interaction is supermodular for ordered exterior signs. -/
theorem energy_order (hJ : ∀ e, 0 ≤ J e) (Λ : Finset Site) (h : τ ≤ κ) (b c : ↥Λ → Bool) :
    energy Λ J g (merge τ b) + energy Λ J g (merge κ c) ≤
      energy Λ J g (merge τ (b ⊓ c)) + energy Λ J g (merge κ (b ⊔ c)) := by
  have hm (x : Site) : sign (merge τ (b ⊓ c) x) =
        min (sign (merge τ b x)) (sign (merge κ c x)) ∧
      sign (merge κ (b ⊔ c) x) = max (sign (merge τ b x)) (sign (merge κ c x)) := by
    by_cases hx : x ∈ Λ
    · simp only [merge_in _ _ hx, Pi.inf_apply, Pi.sup_apply]
      exact ⟨sign_mono.map_min, sign_mono.map_max⟩
    · simp only [merge_out _ _ hx]
      exact ⟨(min_eq_left (sign_mono (h x))).symm, (max_eq_right (sign_mono (h x))).symm⟩
  unfold energy
  rw [add_add_add_comm, add_add_add_comm (∑ e ∈ incidentBonds Λ, _) (∑ x ∈ Λ, _),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun e _ => ?_) (Finset.sum_le_sum fun x _ => ?_)
  · rw [← mul_add, ← mul_add, (hm _).1, (hm _).1, (hm _).2, (hm _).2]
    exact mul_le_mul_of_nonneg_left (Sign.pair_rearrange _ _ _ _) (hJ e)
  · rw [← mul_add, ← mul_add, (hm _).1, (hm _).2, min_add_max]

/-- Increasing functions of the signs are positively correlated. -/
theorem associated_chance (hJ : ∀ e, 0 ≤ J e) (Λ : Finset Site) (g : Site → ℝ)
    (τ : Site → Bool) : Associated (chance Λ J g τ) := by
  refine ⟨fun b => (chance_pos _ _ _ _ _).le, sum_chance _ _ _ _, fun f k hf hk => ?_⟩
  have hl (b c : ↥Λ → Bool) : chance Λ J g τ b * chance Λ J g τ c ≤
      chance Λ J g τ (b ⊓ c) * chance Λ J g τ (b ⊔ c) := by
    simp only [chance, div_mul_div_comm, ← Real.exp_add]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (energy_order hJ Λ le_rfl b c))
      (mul_self_nonneg _)
  have h := fkg (μ := chance Λ J g τ) (f := fun b => f b - f ⊥) (g := fun b => k b - k ⊥)
    (fun b => (chance_pos _ _ _ _ _).le) (fun b => sub_nonneg.mpr (hf bot_le))
    (fun b => sub_nonneg.mpr (hk bot_le)) (fun a b hab => sub_le_sub_right (hf hab) _)
    (fun a b hab => sub_le_sub_right (hk hab) _) hl
  rw [sum_chance, one_mul] at h
  have h1 (F : (↥Λ → Bool) → ℝ) (c : ℝ) :
      (∑ b, chance Λ J g τ b * (F b - c)) = average (chance Λ J g τ) F - c := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_chance, one_mul, average]
    exact congrArg (· - c) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have h2 : (∑ b, chance Λ J g τ b * ((f b - f ⊥) * (k b - k ⊥))) =
      average (chance Λ J g τ) (fun b => f b * k b) - f ⊥ * average (chance Λ J g τ) k -
        k ⊥ * average (chance Λ J g τ) f + f ⊥ * k ⊥ := by
    have hc := sum_chance Λ J g τ
    calc
      _ = ∑ b, (f b * k b * chance Λ J g τ b - f ⊥ * (k b * chance Λ J g τ b) -
          k ⊥ * (f b * chance Λ J g τ b) + f ⊥ * k ⊥ * chance Λ J g τ b) :=
        Finset.sum_congr rfl fun b _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hc, mul_one]
        rfl
  rw [h1, h1, h2] at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
