module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Budget
import Mathlib.Tactic

/-! A finite-volume comparison of the local and global moments under the tilted law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open PhaseDiagram.Periodic (blockMoment)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open Cylinder.Periodic (T)

variable {N L : ℕ+} {β : ℝ} {r k : ℕ} [NeZero r]

theorem gap_budget (N : ℕ+) (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (s : ℝ) (hk : 0 < k) (hl : k ≤ L.val) :
    gap (law N β (prismMap (r*L.val) L.val) s)
      ((cube k).image (prismMap (r*L.val) L.val)) ≤
      3 * coefficient N β * budget r L.val k (fluctuation (T (r*L.val) L) s) := by
  let p := prismMap (r*L.val) L.val
  let ρ := law N β p s
  let f := fluctuation (T (r*L.val) L) s
  have hf : 0 ≤ f := fluctuation_nonneg _ _
  have hn : L.val ≤ r * L.val := Nat.le_mul_of_pos_left _ hr
  have hρ : PhaseDiagram.StationaryPeriod ρ := stationary N β p s
  have hC := coefficient_pos N hβ
  induction eq : L.val - k using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    let B := (cube k).image p
    let u := √(((k : ℝ)^3)⁻¹) + f
    have hu : 0 ≤ u := add_nonneg (Real.sqrt_nonneg _) hf
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hB : B.Nonempty := (cube_nonempty hk).image _
    have hstep (j : Fin 3) : cost ρ B (step p j) ≤ coefficient N β * u := by
      have hc := cost_step N hβ (hL.mul_left r) hL s j hB
      have hcard : B.card = k^3 := (card_image_of_injOn (cube_inj hn hl)).trans (cube_card _)
      rw [hcard, Nat.cast_pow] at hc
      exact hc
    by_cases h2 : 2 * k ≤ L.val
    · have hj := ih (L.val - 2*k) (by omega) (k := 2*k) (by omega) h2 rfl
      have hd : gap ρ B ≤ 3 * k * (coefficient N β * u) +
          gap ρ ((cube (2*k)).image p) :=
        gap_add (cube_nonempty (by decide : 0 < 2)) (fun i => p (k • i))
          (block_double (cube_inj hn hl) (cube_inj hn h2))
          (forward_corner hρ (mul_nonneg hC.le hu) hstep k)
      refine (hd.trans (add_le_add le_rfl hj)).trans ?_
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have hq := next_budget (l := L.val) (f := f) (Nat.cast_nonneg r) hk'
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hq
        (by positivity : 0 ≤ 3 * coefficient N β))
      unfold u f
      ring
    · have hd := gap_le hB (forward_all hρ (mul_nonneg hC.le hu) hstep hn)
      have hq := last_budget (Nat.cast_nonneg r) hk' (by exact_mod_cast hl : (k : ℝ) ≤ L.val)
        (by exact_mod_cast (lt_of_not_ge h2).le) hf
      refine hd.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hq
        (by positivity : 0 ≤ 3 * coefficient N β)))
      rw [Nat.cast_mul]
      unfold u f
      ring

theorem estimate (N : ℕ+) (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val)
    (s : ℝ) (hk : 0 < k) (hl : k ≤ L.val) :
    blockMoment (cube k) (state N β (prismMap (r*L.val) L.val) s) ≤
      moment N β (prismMap (r*L.val) L.val) s +
        6 * coefficient N β * ((4 + 2*(r:ℝ)) / √k +
          (r+1)*(L.val * fluctuation (T (r*L.val) L) s)) := by
  have hC := coefficient_pos N hβ
  have h := gap_budget N hβ hr hL s hk hl
  have he := h.trans (mul_le_mul_of_nonneg_left
    (budget_le (Nat.cast_nonneg k) (fluctuation_nonneg _ _)) (by positivity))
  refine (block_le N β _ s (cube_inj (Nat.le_mul_of_pos_left _ hr) hl)).trans
    (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left he zero_le_two).trans_eq (by ring)


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
