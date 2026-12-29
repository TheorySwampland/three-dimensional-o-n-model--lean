module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Hilbert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Taylor remainder can use the actual L² space of each report
at each position. The common estimate only compares finite masses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report

open Asymptotics Filter Reference
open Meet (PositiveScale window)
open Meet.Trajectory (Position)
open scoped Topology

variable {l : Filter ℕ} {a : ℕ → ℝ}

private theorem position_input {v : ℕ → ℤ → ℝ} (ha : PositiveScale l a)
    (h : ∀ L > (0 : ℝ), Meet.Envelope l (fun s => L * window a s) a v)
    (hv : ∀ s j, 0 ≤ v s j) (i : Position l a) :
    Meet.Green.Input l a (fun s => v s (i.val s)) := by
  obtain ⟨D, hD, hi⟩ := i.size
  have hL : 0 < D + 1 := by positivity
  have hj : ∀ᶠ s in l, ((i.val s).natAbs : ℝ) ≤ (D + 1) * window a s := by
    filter_upwards [hi, ha.large] with s hs hw
    exact hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (zero_le_one.trans hw))
  apply Meet.Green.input_of_envelope ha hL.le
  intro δ hδ
  obtain ⟨C, hC, hb⟩ := h (D + 1) hL δ hδ
  apply IsBigO.of_bound C
  filter_upwards [hb, hj, ha.pos] with s hs hj hp
  rw [Real.norm_of_nonneg (hv _ _), Real.norm_of_nonneg (mul_nonneg hp.le (Real.exp_pos _).le),
    ← mul_assoc]
  exact (hs _ hj).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj hδ.le)) (mul_nonneg hC.le hp.le))

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {u : Letters A} {b : ℕ} {K : Channel b A}
    {w : ℕ → ℝ} {p q : ℕ → ℤ → Letters A} {κ : ℝ}
    {d r : ℕ → ℕ} {S : ℕ → Finset Site}

theorem taylor_hilbert (hp : Track l w K u p κ) (hq : Track l w K u q κ)
    (hκ : 0 < κ) (ha : PositiveScale l a)
    (hρ : ∀ k : ℕ, 2 ≤ k → ∀ L > (0 : ℝ),
      Meet.Envelope l (fun s => L * window a s) a (fun s j => distance k (d k) (p s j) (q s j)))
    (i : Position l a) (h : ∀ s, K.support (S s) ⊆ Meet.Reading.cubes.box (r s + 1))
    {M : ℕ} (hs : (fun s => (r s : ℝ)) =O[l] fun s => window a s ^ M)
    {X : ∀ s, (↥(S s) → A) → (↥(Meet.Reading.cubes.box (r s + 1)) → A) → ℝ}
    (hX : ∀ᶠ s in l, ∀ y x, |X s y x| ≤ 1) {k : ℕ} (hk : 0 < k) (N : ℕ) :
    let P := fun s j => Meet.Reading.Hilbert.sample (p s j) (Meet.Reading.positive (hp.floor s j) hκ)
    let Q := fun s j => Meet.Reading.Hilbert.sample (q s j) (Meet.Reading.positive (hq.floor s j) hκ)
    ∀ᶠ n in atTop, (fun s =>
      Meet.Taylor.remainder (P s (i.val s)) (Q s (i.val s)) (h s) n k (X s))
        =O[l] fun s => a s ^ N := by
  intro P Q
  filter_upwards [eventually_ge_atTop (2 * N)] with n hn
  let j := (n + 2) * k
  have hj : n + 2 ≤ j := Nat.le_mul_of_pos_right _ hk
  have hj₂ : 2 ≤ j := by omega
  have hin := position_input ha (hρ j hj₂) (fun s i =>
    distance_nonneg j (d j) (p s i) (q s i)) i
  have hslow := Meet.Taylor.slow_of_poly ha hs
  obtain ⟨D, hD⟩ := weight_slow d j hj₂
  refine Meet.Taylor.arbitrary (C := Meet.Taylor.costBoth n k * 2) (k := j)
    ha (by omega) hin ((Meet.Taylor.slow_loss ha hslow κ).mul
      (Meet.Taylor.slow_weight ha hslow hD)) ?_
  filter_upwards [hX] with s hx
  refine ⟨Meet.Taylor.nonneg _ _ _ _ _ _, (Meet.Taylor.bound _ _ _ hκ
    (hp.floor s (i.val s)) (hq.floor s (i.val s)) n hk hx).trans ?_⟩
  have hm := moment_le (show 0 < j by omega) (d j) (p s (i.val s)) (q s (i.val s)) (r s)
  have hz := Meet.Taylor.loss_nonneg κ (Meet.Reading.cubes.box (r s + 1))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (by norm_num) (pow_nonneg hz j))) (Meet.Taylor.cost_nonneg n k)).trans_eq ?_
  rw [weight, mul_assoc (Meet.Taylor.loss _ _), mul_pow (Meet.Taylor.loss _ _)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report
end
