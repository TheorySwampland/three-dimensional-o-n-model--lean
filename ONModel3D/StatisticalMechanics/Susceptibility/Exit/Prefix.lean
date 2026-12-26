module

public import ONModel3D.StatisticalMechanics.Susceptibility.Exit.Step

/-! Stop at the first exterior jump. At that jump the tail is bounded by
the unweakened response, and the quotient of partition functions replaces
the full vacuum by the vacuum on the induced subgraph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit

open QuantumFieldTheory.SpinField.NonGaussian
open Bridge
open Average.Transfer (Reading hold hold_mono load step_eval)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (g : Bridge.Graph V E) (W : Finset V) {q : V → ℝ}

def stopped (y x : V) : Reading V := if x ∈ W then column g y x else 0

def flux (y x z : V) : ℝ :=
  if x ∈ W ∧ z ∉ W then g.jump x z * response g 1 z y else 0

def price (y x : V) := quotient g W * ∑ z, flux g W y x z

theorem price_nonneg (y x : V) : 0 ≤ price g W y x :=
  mul_nonneg (quotient_pos _ _).le (Finset.sum_nonneg fun z _ =>
    ite_nonneg (mul_nonneg (g.jump_nonneg x z) (response_nonneg _ _ _ _)) le_rfl)

theorem held_tail (hq : 0 ≤ q) (hq' : q ≤ 1) (x z y : V) :
    hold x (column g y z) q ≤
      quotient g W * response g 1 z y * hold x (zeroPoint (inside g W)) q := by
  have h : hold x (column g y z) q ≤
      hold x ((quotient g W * response g 1 z y) • zeroPoint (inside g W)) q :=
    hold_mono x hq fun r hr hr' => source_bound g W hr (hr'.trans hq') z y
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul] at h
  exact h

theorem jump_le (hq : 0 ≤ q) (hq' : q ≤ 1) {x : V} (hx : x ∈ W) (z y : V) :
    g.jump x z * hold x (column g y z) q ≤
      quotient g W * flux g W y x z * hold x (zeroPoint (inside g W)) q +
      (inside g W).jump x z * hold x (stopped g W y z) q := by
  by_cases hz : z ∈ W
  · simp [inside_jump, stopped, flux, hx, hz]
  simp only [inside_jump, flux, hx, hz, not_false_eq_true, and_self, ite_true, and_false,
    ite_false, zero_mul, add_zero]
  exact (mul_le_mul_of_nonneg_left (held_tail g W hq hq' x z y) (g.jump_nonneg _ _)).trans_eq
    (by ring)

theorem stop_step {y : V} (hy : y ∉ W) (x : V) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    stopped g W y x q ≤ load (price g W y) (zeroPoint (inside g W)) x q +
      Average.Transfer.step (inside g W) (stopped g W y) x q := by
  by_cases hx : x ∈ W
  · have hn : x ≠ y := fun h => hy (h ▸ hx)
    rw [stopped, ite_eq_left hx, column_step g hq, ite_eq_right hn, zero_add, step_eval, step_eval,
      load, ContinuousMap.smul_apply, smul_eq_mul, price, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => jump_le g W hq hq' hx z y
  simp [step_eval, stopped, load, price, flux, hx, inside_jump]

theorem cut_source {x y : V} (hx : x ∈ W) (hy : y ∉ W) :
    source g 1 x y ≤ ∑ z, price g W y z * source (inside g W) 1 x z := by
  have h := subsolution_le (inside g W) (price_nonneg g W y)
    (F := stopped g W y) (fun z _ hq hq' => stop_step g W hy z hq hq') x
  rw [stopped, ite_eq_left hx] at h
  exact h

theorem cut_response {x y : V} (hx : x ∈ W) (hy : y ∉ W) :
    response g 1 x y ≤ ∑ a, ∑ b, flux g W y a b * response (inside g W) 1 x a := by
  apply le_of_mul_le_mul_left _ (vacuum_pos g 1)
  rw [← source_eq]
  refine (cut_source g W hx hy).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [price, quotient, source_eq, ← Finset.sum_mul]
  have h := vacuum_pos (inside g W) 1
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit
end
