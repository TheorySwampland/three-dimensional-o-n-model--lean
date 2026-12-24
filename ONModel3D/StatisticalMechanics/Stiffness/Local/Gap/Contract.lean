module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Flux
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Monotone
import Mathlib.Tactic.Linarith

/-! The chain on a fine grid contracts the pairing of `T` with increasing
functions. The step size is a fixed multiple of the squared spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap

open Filter
open QuantumFieldTheory.SpinField.Critical.AmplitudeGrid (monotone_level)
open scoped Classical

variable {V : Type} [Fintype V] {W T : (V → ℝ) → ℝ} {v D S : V → (V → ℝ) → ℝ} {c : V → ℝ}

/-- The logarithm of the weight at the grid points. -/
def energy (W : (V → ℝ) → ℝ) (n : ℕ) (u : V → Fin (n + 2)) : ℝ := W (point n u)

/-- The weight at the grid points. -/
def weight (W : (V → ℝ) → ℝ) (n : ℕ) (u : V → Fin (n + 2)) : ℝ := Real.exp (energy W n u)

omit [Fintype V] in
theorem weight_pos (W : (V → ℝ) → ℝ) (n : ℕ) (u : V → Fin (n + 2)) : 0 < weight W n u :=
  Real.exp_pos _

theorem Drift.pairing (h : Drift W T v D S c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : (V → Fin (n + 2)) → ℝ) (B : ℝ), Monotone U → (∀ u, |U u| ≤ B) →
      pair (weight W n) U (fun u => T (point n u)) ≤
        (n + 1 : ℝ) ^ 2 * form (energy W n) c U (fun u => T (point n u)) +
          ε * B * size V n := by
  let η := ε / (3 * (Fintype.card V + 1))
  have hη : 0 < η := by positivity
  filter_upwards [eventually_all.mpr fun i => h.edge i hη,
    eventually_all.mpr fun i => h.parts i hη] with n h1 h2 U B hU hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => 0)
  have hs := size_pos V n
  have h3 (i : V) : -∑ u, U u * D i (point n u) - 3 * η * B * size V n ≤
      (n + 1 : ℝ) ^ 2 * (c i * ∑ u, flow (energy W n) u (up i u) *
        ((U (up i u) - U u) * (T (point n (up i u)) - T (point n u)))) := by
    have h4 : (n + 1 : ℝ) * ∑ u, (U (up i u) - U u) *
        (Real.exp (W (point n u)) * v i (point n u) - η) ≤
        (n + 1 : ℝ) * ∑ u, (U (up i u) - U u) * (flow (energy W n) u (up i u) *
          (c i * ((T (point n (up i u)) - T (point n u)) * (n + 1)))) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
      by_cases hu : IsMax (u i)
      · rw [up_of_isMax hu, sub_self, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h1 i u hu) (sub_nonneg.mpr (hU (le_up i u)))
    have h5 : (n + 1 : ℝ) * ∑ u, (U (up i u) - U u) *
        (Real.exp (W (point n u)) * v i (point n u) - η) =
        (n + 1 : ℝ) * ∑ u, (U (up i u) - U u) * (Real.exp (W (point n u)) * v i (point n u)) -
          η * ((n + 1 : ℝ) * ∑ u, (U (up i u) - U u)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have h6 : (n + 1 : ℝ) * ∑ u, (U (up i u) - U u) * (flow (energy W n) u (up i u) *
          (c i * ((T (point n (up i u)) - T (point n u)) * (n + 1)))) =
        (n + 1 : ℝ) ^ 2 * (c i * ∑ u, flow (energy W n) u (up i u) *
          ((U (up i u) - U u) * (T (point n (up i u)) - T (point n u)))) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    have h7 := mul_le_mul_of_nonneg_left (sum_increment_le i hB) hη.le
    have h8 := h2 i U B hB
    rw [h5, h6] at h4
    linarith
  have h9 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
  rw [← Finset.mul_sum] at h9
  change _ ≤ _ * form (energy W n) c U (fun u => T (point n u)) at h9
  have h10 : ∑ i, (-∑ u, U u * D i (point n u) - 3 * η * B * size V n) =
      pair (weight W n) U (fun u => T (point n u)) -
        Fintype.card V * (3 * η * B * size V n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_comm, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_neg_distrib, pair]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, h.divergence _ (point_cube n u), weight, energy]
    ring
  rw [h10] at h9
  have h11 : (Fintype.card V : ℝ) * (3 * η * B * size V n) ≤ ε * B * size V n := by
    have h12 : (Fintype.card V : ℝ) * (3 * η) ≤ ε := by
      simp only [η]
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    calc _ = (Fintype.card V : ℝ) * (3 * η) * (B * size V n) := by ring
      _ ≤ ε * (B * size V n) := mul_le_mul_of_nonneg_right h12 (mul_nonneg hB0 hs.le)
      _ = _ := by ring
  linarith

/-- The mean of `T` over the grid. -/
def center (W T : (V → ℝ) → ℝ) (n : ℕ) : ℝ :=
  pair (weight W n) (fun u => T (point n u)) 1 / pair (weight W n) 1 1

theorem weight_total_pos (W : (V → ℝ) → ℝ) (n : ℕ) : 0 < pair (weight W n) 1 1 := by
  refine Finset.sum_pos (fun u _ => ?_) Finset.univ_nonempty
  simpa using weight_pos W n u

theorem Drift.energy_supermodular (h : Drift W T v D S c) (n : ℕ) :
    Supermodular (energy W n) := by
  intro x y
  have hm := point_mono (V := V) n
  have e1 : point n (x ⊓ y) = point n x ⊓ point n y :=
    funext fun i => (monotone_level n).map_inf (x i) (y i) |> congrArg Subtype.val
  have e2 : point n (x ⊔ y) = point n x ⊔ point n y :=
    funext fun i => (monotone_level n).map_sup (x i) (y i) |> congrArg Subtype.val
  rw [energy, energy, energy, energy, e1, e2]
  exact h.supermodular _ (point_cube n x) _ (point_cube n y)

theorem form_smul {n : ℕ} (ω : (V → Fin (n + 2)) → ℝ) (δ : ℝ) (f g : (V → Fin (n + 2)) → ℝ) :
    form ω (fun i => δ * c i) f g = δ * form ω c f g := by
  simp only [form, Finset.mul_sum, mul_assoc]

theorem Drift.exists_contracts (h : Drift W T v D S c) : ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, Contracts (weight W n) (walk (energy W n) fun i => κ * c i)
      (fun u => T (point n u) - center W T n) (κ / (n + 1) ^ 2) (ε * size V n) := by
  obtain ⟨M, hM, hM'⟩ := exists_grid_bound h.contW
  have hc0 : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => (h.pos i).le
  let κ := 1 / ((∑ i, c i + 1) * (2 * Real.exp M))
  have hκ : 0 < κ := by positivity
  refine ⟨κ, hκ, fun ε hε => ?_⟩
  filter_upwards [h.pairing (half_pos hε)] with n hn
  let ω := energy W n
  have hrate (x y : V → Fin (n + 2)) : rate ω x y ≤ Real.exp M := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := (abs_le.mp (hM' _ (point_cube n x))).1
    have h2 := (abs_le.mp (hM' _ (point_cube n y))).2
    simp only [ω, energy]
    linarith
  have hsmall : Small ω (fun i => κ * c i) (Real.exp M) := by
    refine ⟨h.energy_supermodular n, fun i => (mul_pos hκ (h.pos i)).le, fun _ _ => hrate _ _,
      fun _ _ => hrate _ _, ?_⟩
    rw [← Finset.mul_sum, mul_assoc]
    simp only [κ]
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hZ := weight_total_pos W n
  let m := center W T n
  let F (u : V → Fin (n + 2)) := T (point n u)
  have hcenter : pair (weight W n) F 1 = m * pair (weight W n) 1 1 :=
    (div_mul_cancel₀ _ hZ.ne').symm
  have hsub (U : (V → Fin (n + 2)) → ℝ) : pair (weight W n) U (fun u => F u - m) =
      pair (weight W n) U F - m * pair (weight W n) U 1 := by
    simp only [pair, Pi.one_apply, mul_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  have hf0 (f : (V → Fin (n + 2)) → ℝ) (a : ℝ) : form ω c f (fun _ => a) = 0 := by
    simp [form]
  have hm : |m| * pair (weight W n) 1 1 ≤ ε / 2 * size V n := by
    have h1 := hn (fun _ => 1) 1 monotone_const fun _ => by simp
    have h2 := hn (fun _ => -1) 1 monotone_const fun _ => by simp
    rw [form_comm, hf0] at h1
    rw [form_comm, hf0] at h2
    have e1 : pair (weight W n) (fun _ => (1 : ℝ)) F = m * pair (weight W n) 1 1 := by
      rw [pair_comm]
      exact hcenter
    have e2 : pair (weight W n) (fun _ => (-1 : ℝ)) F = -(m * pair (weight W n) 1 1) := by
      rw [← e1, pair, pair, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    change pair (weight W n) _ F ≤ _ at h1 h2
    rw [e1] at h1
    rw [e2] at h2
    have e3 : |m| * pair (weight W n) 1 1 = |m * pair (weight W n) 1 1| := by
      rw [abs_mul, abs_of_pos hZ]
    rw [e3, abs_le]
    constructor <;> linarith
  refine ⟨weight_pos W n, fun f g => ?_, fun f hf => hsmall.monotone hf,
    fun f B hB x => hsmall.abs_le hB x, fun f g hf hg => (h.energy_supermodular n).association hf hg,
    ?_, fun U B hU hB => ?_⟩
  · have h1 := pair_walk ω (fun i => κ * c i) f g
    have h2 := pair_walk ω (fun i => κ * c i) g f
    change pair (weight W n) _ _ = pair (weight W n) _ _ - _ at h1 h2
    rw [h1, pair_comm _ f (walk _ _ g), h2, form_comm, pair_comm]
  · rw [pair_comm, hsub, pair_comm _ 1 F, hcenter, sub_self]
  · have hp : 0 < (n + 1 : ℝ) := by positivity
    have h1 : pair (weight W n) (walk ω (fun i => κ * c i) U) (fun u => F u - m) =
        pair (weight W n) U (fun u => F u - m) - κ * form ω c U F := by
      have h2 := pair_walk ω (fun i => κ * c i) U fun u => F u - m
      rw [form_smul] at h2
      have h3 : form ω c U (fun u => F u - m) = form ω c U F := by
        simp only [form, sub_sub_sub_cancel_right]
      rw [h3] at h2
      exact h2
    have h2 := hn U B hU hB
    change pair (weight W n) U F ≤ (n + 1 : ℝ) ^ 2 * form ω c U F + _ at h2
    have h3 : |m * pair (weight W n) U 1| ≤ ε / 2 * size V n * B := by
      have hU1 : |pair (weight W n) U 1| ≤ B * pair (weight W n) 1 1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [pair, Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        rw [abs_mul, abs_of_pos (weight_pos W n u)]
        simp only [Pi.one_apply, mul_one, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB u) (weight_pos W n u).le
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => 0)
      rw [abs_mul]
      calc |m| * |pair (weight W n) U 1| ≤ |m| * (B * pair (weight W n) 1 1) :=
            mul_le_mul_of_nonneg_left hU1 (abs_nonneg _)
        _ = |m| * pair (weight W n) 1 1 * B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hm hB0
    have h4 := (abs_le.mp h3).1
    have h5 : pair (weight W n) U (fun u => F u - m) - ε * size V n * B ≤
        (n + 1 : ℝ) ^ 2 * form ω c U F := by
      rw [hsub]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ κ / (n + 1 : ℝ) ^ 2 by positivity)
    have h7 : κ / (n + 1 : ℝ) ^ 2 * ((n + 1 : ℝ) ^ 2 * form ω c U F) = κ * form ω c U F := by
      field_simp
    rw [h7] at h6
    rw [h1]
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap
end
