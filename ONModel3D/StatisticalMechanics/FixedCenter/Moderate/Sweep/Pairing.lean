module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PairingVisit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The pairing of the estimator with the readings along the schemes of the visits, moderate.md,
section 四, paragraph 配对. The coin of a successful reading has the chance `p`, which turns
the one-site bound into the cost of the visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory

namespace Visit

variable {I C : Type} {n m : ℕ} {V : Visit I C n m}

/-- The two steps which read the first coordinate of the visited sites. -/
theorem sum_slot_le (f : Step n m → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ i, (f (slot 0 i 0) + f (slot 1 i 0)) ≤ ∑ j, f j := by
  let g (q : Fin n × Bool) : Step n m := slot (if q.2 then 0 else 1) q.1 0
  have hg : Function.Injective g := fun q q' h => by
    obtain ⟨h1, h2, -⟩ := slot_injective h
    refine Prod.ext h2 ?_
    cases h3 : q.2 <;> cases h4 : q'.2 <;> simp [h3, h4] at h1 ⊢
  calc
    _ = ∑ q : Fin n × Bool, f (g q) := by simp [Fintype.sum_prod_type, g]
    _ = ∑ j ∈ Finset.univ.map ⟨g, hg⟩, f j := (Finset.sum_map Finset.univ ⟨g, hg⟩ f).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg hf

variable [Fintype I] [DecidableEq I] [DecidableEq C] {D : Data I C} {K : ℝ}

/-- (C) The pairing with the numerical constant `16`. -/
theorem pair_bound (hD : D.Valid) (hV : V.Valid D K) (hK : 0 ≤ K) :
    V.PairBound D (16 * (K + 1)) := by
  intro w w' w'' hw hc
  have hp := hV.p_pos
  let E (ω : Fin n → Bool) (j : Step n m) : ℝ :=
    ∫ z, D.cost ((V.scheme ω).coord j) (w ω j) (w' ω j) z ∂D.law
  let S (i : Fin n) (ω : Fin n → Bool) : ℝ := ∫ z, V.share ω i z ^ 2 ∂D.law
  let B (i : Fin n) (ω : Fin n → Bool) : ℝ := 4 / V.h * ∫ z, (V.d i ω z ^ 2 * V.share ω i z +
    V.x i ω z * (1 - V.x i ω z * V.share ω i z)) ∂D.law
  let G (i : Fin n) (ω : Fin n → Bool) : ℝ :=
    ∫ z, Moderate.cost V.h V.p V.l (V.x i ω z) (V.d i ω z) ∂D.law
  have hq := V.chance_nonneg hp.le hV.p_le
  have h1 (ω) : ∫ z, (∑ i, V.guess ω i z) * readings D (V.scheme ω) (w ω) (w' ω) z ∂D.law =
      ∑ i, ∑ j, V.pairing D w w' i j ω := by
    have t (i j) := (hV.tame_guess ω i).mul (hD.tame_flux (κ := (V.scheme ω).coord j)
      ((hw ω).smooth j).tame ((hw ω).smooth j).tame')
    simp only [readings, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun i _ => (Tame.sum _ fun j _ => t i j).integrable hD]
    exact Finset.sum_congr rfl fun i _ =>
      integral_finsetSum _ fun j _ => (t i j).integrable hD
  have h2 (i) : ∑ ω, V.chance ω *
      (V.pairing D w w' i (slot 0 i 0) ω + V.pairing D w w' i (slot 1 i 0) ω) ≤
        ∑ ω, V.chance ω * (16 * (K + 1) * G i ω +
          1 / 4 * (E ω (slot 0 i 0) + E ω (slot 1 i 0))) := by
    have hS : ∑ ω, V.chance ω * (if ω i then S i ω else 0) = V.p * ∑ ω, V.chance ω * S i ω := by
      refine V.sum_chance_coin i (S i) fun ω b => ?_
      have h := (hV.causal i (Function.update ω i b) ω fun u hu =>
        Function.update_of_ne hu.ne _ _).2.1
      simp only [S, share, h]
    calc
      _ ≤ ∑ ω, V.chance ω * (16 * K / V.p ^ 2 * (if ω i then S i ω else 0) + B i ω +
          1 / 4 * (E ω (slot 0 i 0) + E ω (slot 1 i 0))) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hV.pairing_le hD (hw ω) i) (hq ω)
      _ = 16 * K / V.p ^ 2 * (∑ ω, V.chance ω * (if ω i then S i ω else 0)) +
          ∑ ω, V.chance ω * (B i ω + 1 / 4 * (E ω (slot 0 i 0) + E ω (slot 1 i 0))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      _ = ∑ ω, V.chance ω * (16 * K / V.p * S i ω + B i ω +
          1 / 4 * (E ω (slot 0 i 0) + E ω (slot 1 i 0))) := by
        rw [hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        field_simp
        ring
      _ ≤ _ := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (add_le_add_left (hV.visit_le hD hK ω i) _) (hq ω)
  calc
    _ = ∑ i, ∑ j, ∑ ω, V.chance ω * V.pairing D w w' i j ω := by
      simp only [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ ω, V.chance ω *
        (V.pairing D w w' i (slot 0 i 0) ω + V.pairing D w w' i (slot 1 i 0) ω) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_eq_add (slot 0 i 0) (slot 1 i 0)
        (fun h => absurd (slot_injective h).1 (by decide))
        fun j hj => hV.sum_pairing hD hw hc i j hj, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => (mul_add _ _ _).symm
    _ ≤ ∑ i, ∑ ω, V.chance ω * (16 * (K + 1) * G i ω +
        1 / 4 * (E ω (slot 0 i 0) + E ω (slot 1 i 0))) := Finset.sum_le_sum fun i _ => h2 i
    _ = 16 * (K + 1) * V.total D +
        1 / 4 * ∑ ω, V.chance ω * ∑ i, (E ω (slot 0 i 0) + E ω (slot 1 i 0)) := by
      simp only [total, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => by ring
      · rw [Finset.sum_comm, Finset.sum_comm (γ := Fin n)]
        congr 1 <;> exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (sum_slot_le (E ω) fun j => Valid.cost_nonneg hD _ _ _) (hq ω))
          (by norm_num)) _

end Visit

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
