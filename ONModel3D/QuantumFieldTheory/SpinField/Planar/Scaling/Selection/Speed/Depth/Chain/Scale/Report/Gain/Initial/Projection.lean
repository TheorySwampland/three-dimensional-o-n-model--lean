module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Observe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The symmetric mixture transports contrast moments through a
common private kernel, including projection of a finer record. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset Reference
open Meet (Pair contrast)
open Meet.Reading (record project)
open scoped Classical

private def mix (P : Pair) : Pair where
  Ω := P.Ω
  atoms := P.atoms
  p x := (P.p x + P.q x) / 2
  q x := (P.p x + P.q x) / 2
  left x hx := div_nonneg (add_nonneg (P.left x hx) (P.right x hx)) zero_le_two
  right x hx := div_nonneg (add_nonneg (P.left x hx) (P.right x hx)) zero_le_two

private theorem mix_shift {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p + q) / 2 * (1 + contrast p q) = p := by
  by_cases h : p + q = 0
  · have hp' : p = 0 := by linarith only [h, hp, hq]
    rw [h, zero_div, zero_mul, hp']
  unfold contrast
  field_simp [h]
  ring

theorem moment_postprocess {P T : Pair} (K : P.Ω → T.Ω → ℝ)
    (hK : ∀ x ∈ P.atoms, ∀ y ∈ T.atoms, 0 ≤ K x y)
    (hrow : ∀ x ∈ P.atoms, ∑ y ∈ T.atoms, K x y ≤ 1)
    (hp : ∀ y ∈ T.atoms, T.p y = ∑ x ∈ P.atoms, P.p x * K x y)
    (hq : ∀ y ∈ T.atoms, T.q y = ∑ x ∈ P.atoms, P.q x * K x y)
    (k : ℕ) : T.moment k ≤ P.moment k := by
  let Z (x : P.Ω) := 1 + contrast (P.p x) (P.q x)
  let W (y : T.Ω) := 1 + contrast (T.p y) (T.q y)
  have ho : Meet.Sparse.Observation (mix P) (mix T) Z W := by
    refine ⟨K, hK, hrow, fun y hy => ?_⟩
    change T.Ω at y
    have hm : (mix T).q y = ∑ x ∈ P.atoms, (mix P).q x * K x y := by
      change (T.p y + T.q y) / 2 = ∑ x ∈ P.atoms, (P.p x + P.q x) / 2 * K x y
      rw [hp y hy, hq y hy, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun x _ => by ring
    refine ⟨hm, hm, ?_⟩
    change (T.p y + T.q y) / 2 * W y = ∑ x ∈ P.atoms, (P.p x + P.q x) / 2 * Z x * K x y
    unfold W Z
    rw [mix_shift (T.left y hy) (T.right y hy), hp y hy]
    exact sum_congr rfl fun x hx => by rw [mix_shift (P.left x hx) (P.right x hx)]
  simpa only [mix, Z, W, add_sub_cancel_left, div_one, Pair.moment] using ho.moment 1 k

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem moment_marginal (p q : Letters A) {B C : Finset Site} (h : B ⊆ C) (k : ℕ) :
    (record p q B).moment k ≤ (record p q C).moment k := by
  let K (x : ↥C → A) (y : ↥B → A) : ℝ := if project h x = y then 1 else 0
  have hK (x : ↥C → A) (y : ↥B → A) : 0 ≤ K x y := by
    unfold K
    split <;> norm_num
  have hrow (x : ↥C → A) : ∑ y, K x y ≤ 1 := by simp [K]
  have hf (v : Letters A) (y : ↥B → A) :
      entries v B y = ∑ x, entries v C x * K x y := by
    simp_rw [K, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    exact (Meet.Reading.fiber v.toMeasure h y).symm
  exact moment_postprocess K (fun x _ y _ => hK x y) (fun x _ => hrow x)
    (fun y _ => hf p y) (fun y _ => hf q y) k

theorem initial_of_refinement {d : ℝ} {k : ℕ} (hd : 0 < d) (hd' : d ≤ 1/2) (hk : 2 ≤ k)
    (p q : Letters A)
    (hb : ∀ n : ℕ, (1 + (n : ℝ)) ^ 4 * d < 1 → ∃ B : Finset Site, box n ⊆ B ∧
      badMass (record p q B) (d ^ 2) ≤ d ^ (2 * k)) :
    distance k 4 p q ≤ d := by
  apply initial_of_moments hd hk p q
  intro n hn
  obtain ⟨B, hB, hb⟩ := hb n hn
  exact (moment_marginal p q hB k).trans (record_moment_le_bad hd hd' hk p q B hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
