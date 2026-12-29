module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Improve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Observe
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A finite completed history supplies the initial strong-distance
estimate when the physical cylinder is its common observation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Filter Finset Reference
open Meet (Pair PositiveScale)
open Meet.Reading (record)
open Meet.Sparse (Observation)
open scoped Topology

theorem moment_le_of_observation {P T : Pair} {Z : P.Ω → ℝ} {W : T.Ω → ℝ}
    (ho : Observation P T Z W) {d : ℝ} {k : ℕ}
    (hd : 0 < d) (hd' : d ≤ 1/2) (hk : 2 ≤ k)
    (htotal : ∑ x ∈ P.atoms, (P.p x + P.q x) / 2 = 1)
    (hb : badMass P (d ^ 2) ≤ d ^ (2 * k)) :
    T.moment k ≤ d ^ k := by
  obtain ⟨K, hK, hrow, hkern⟩ := ho
  refine (moment_postprocess K hK hrow (fun y hy => (hkern y hy).1)
    (fun y hy => (hkern y hy).2.1) k).trans ?_
  have hhalf : d ^ k ≤ 1/2 := by
    have h := pow_le_pow_of_le_one hd.le (hd'.trans (by norm_num : (1/2 : ℝ) ≤ 1))
      (show 1 ≤ k by omega)
    rw [pow_one] at h
    exact h.trans hd'
  calc
    _ ≤ (d ^ 2) ^ k + badMass P (d ^ 2) := moment_le_bad P htotal (sq_nonneg d) k
    _ ≤ (d ^ 2) ^ k + d ^ (2 * k) := add_le_add le_rfl hb
    _ = (2 * d ^ k) * d ^ k := by
      rw [← pow_mul, two_mul k, pow_add, two_mul (d ^ k), add_mul]
    _ ≤ d ^ k := mul_le_of_le_one_left (pow_nonneg hd.le _) (by linarith only [hhalf])

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem initial_of_observations {d : ℝ} {k : ℕ} (hd : 0 < d) (hd' : d ≤ 1/2) (hk : 2 ≤ k)
    (p q : Letters A)
    (hb : ∀ n : ℕ, (1 + (n : ℝ)) ^ 4 * d < 1 → ∃ P : Pair,
      (∑ x ∈ P.atoms, (P.p x + P.q x) / 2 = 1) ∧
      Observation P (record p q (box n)) (fun _ => 0) (fun _ => 0) ∧
      badMass P (d ^ 2) ≤ d ^ (2 * k)) :
    distance k 4 p q ≤ d := by
  apply initial_of_moments hd hk p q
  intro n hn
  obtain ⟨P, htotal, ho, hbad⟩ := hb n hn
  exact moment_le_of_observation ho hd hd' hk htotal hbad

variable {l : Filter ℕ} {w : ℕ → ℝ} {m : ℕ} {p q : ℕ → ℤ → Letters A} {τ : ℝ}

theorem of_observations (hw : PositiveScale l w) (hτ : 0 < τ)
    (h : ∀ k : ℕ, 2 ≤ k → ∀ B > (0 : ℝ), ∀ a : ℕ, 4 ≤ a → ∃ C > (0 : ℝ), ∀ L : ℝ,
      ∀ᶠ s in sample l w m L, near p q a C s →
        ∀ j : ℤ, (j.natAbs : ℝ) ≤ B * (1 - Real.log s.2) →
          ∀ n : ℕ, (1 + (n : ℝ)) ^ 4 * s.2 ^ τ < 1 → ∃ P : Pair,
            (∑ x ∈ P.atoms, (P.p x + P.q x) / 2 = 1) ∧
            Observation P (record (p s.1.1 (s.1.2.val + j)) (q s.1.1 (s.1.2.val + j))
              (box n)) (fun _ => 0) (fun _ => 0) ∧
            badMass P ((s.2 ^ τ) ^ 2) ≤ (s.2 ^ τ) ^ (2 * k)) :
    Initial l w m p q τ := by
  intro k hk B hB a ha
  obtain ⟨C, hC, hh⟩ := h k hk B hB a ha
  refine ⟨C, hC, fun L => ?_⟩
  have hr := radius hw m L
  have ht : Tendsto (fun s : Test w L => s.2 ^ τ) (sample l w m L) (𝓝 0) := by
    simpa only [Real.zero_rpow hτ.ne'] using hr.zero.rpow_const (Or.inr hτ.le)
  filter_upwards [hr.pos, ht.eventually_le_const (by norm_num : (0 : ℝ) < 1/2), hh L]
    with s hs hs' hb hnear j hj
  exact initial_of_observations (Real.rpow_pos_of_pos hs _) hs' hk _ _ (hb hnear j hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
