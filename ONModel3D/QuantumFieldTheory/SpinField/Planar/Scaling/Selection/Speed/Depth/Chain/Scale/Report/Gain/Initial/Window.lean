module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.History
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Shield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The allowed number of revelations is absorbed by the gap between
the local contrast threshold and the final comparison scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Asymptotics Filter Finset Reference
open Meet (PositiveScale window)
open Meet.Reading (record)
open Meet.Sparse (History Observation)
open scoped Topology

private theorem window_mul_rpow {ι : Type*} {l : Filter ι} {z : ι → ℝ}
    (hz : PositiveScale l z) (J : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ s in l, window z s ^ J * z s ^ σ ≤ 1 := by
  have ht := (isLittleO_pow_exp_pos_mul_atTop J hσ).comp_tendsto hz.window_top
  filter_upwards [hz.pos, hz.large, ht.bound (inv_pos.mpr (Real.exp_pos σ))] with s hp hl ht
  rw [Function.comp_apply, Function.comp_apply,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hl) _),
    Real.norm_of_nonneg (Real.exp_pos _).le] at ht
  refine (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hp.le σ)).trans_eq ?_
  rw [Real.rpow_def_of_pos hp, mul_assoc, ← Real.exp_add, window, show
    σ * (1 - Real.log (z s)) + Real.log (z s) * σ = σ by ring,
    inv_mul_cancel₀ (Real.exp_pos σ).ne']

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter ℕ} {w : ℕ → ℝ} {m : ℕ} {p q : ℕ → ℤ → Letters A} {τ : ℝ}

theorem of_histories (hw : PositiveScale l w) (hτ : 0 < τ)
    (h : ∀ k : ℕ, 2 ≤ k → ∀ B > (0 : ℝ), ∀ a : ℕ, 4 ≤ a → ∀ M : ℕ,
      ∃ C > (0 : ℝ), ∃ J : ℕ, ∀ L : ℝ,
      ∀ᶠ s in sample l w m L, near p q a C s →
        ∀ j : ℤ, (j.natAbs : ℝ) ≤ B * (1 - Real.log s.2) →
          ∀ n : ℕ, (1 + (n : ℝ)) ^ 4 * s.2 ^ τ < 1 → ∃ F : History,
            (∑ x ∈ F.law.atoms, (F.law.p x + F.law.q x) / 2 = 1) ∧
            Observation F.law (record (p s.1.1 (s.1.2.val + j)) (q s.1.1 (s.1.2.val + j))
              (box n)) (fun _ => 0) (fun _ => 0) ∧
            (F.length : ℝ) ≤ s.2 ^ (-3 * τ) * (1 - Real.log s.2) ^ J ∧
            F.Shield (s.2 ^ M) ∧
            ∀ i < F.length,
              badMass (F.step i).joint.data (s.2 ^ (6 * τ)) ≤ s.2 ^ M ∧
              badMass (F.step i).prior.data (s.2 ^ (6 * τ)) ≤ s.2 ^ M) :
    Initial l w m p q τ := by
  apply of_observations hw hτ
  intro k hk B hB a ha
  obtain ⟨M, hM⟩ := exists_nat_gt (τ / 2 * ((4 * k + 16 : ℕ) : ℝ))
  obtain ⟨C, hC, J, hh⟩ := h k hk B hB a ha M
  refine ⟨C, hC, fun L => ?_⟩
  have hr := radius hw m L
  have hτ' := half_pos hτ
  have ht : Tendsto (fun s : Test w L => s.2 ^ (τ / 2)) (sample l w m L) (𝓝 0) := by
    simpa only [Real.zero_rpow hτ'.ne'] using hr.zero.rpow_const (Or.inr hτ'.le)
  filter_upwards [hr.pos, hr.zero.eventually_le_const one_pos,
    ht.eventually_le_const (by norm_num : (0 : ℝ) < 1/40), window_mul_rpow hr J hτ', hh L]
    with s hs hs₁ hx₁ hpoly hhist hnear j hj n hn
  obtain ⟨F, htotal, ho, hlen, hshield, hloc⟩ := hhist hnear j hj n hn
  refine ⟨F.law, htotal, ho, ?_⟩
  let x := s.2 ^ (τ / 2)
  have hx : 0 < x := Real.rpow_pos_of_pos hs _
  have hpow (k : ℕ) : x ^ k = s.2 ^ ((τ / 2) * (k : ℝ)) :=
    (Real.rpow_mul_natCast hs.le _ _).symm
  have hN : F.length * x ^ 7 ≤ 1 := calc
    _ ≤ s.2 ^ (-3 * τ) * (1 - Real.log s.2) ^ J * x ^ 7 :=
      mul_le_mul_of_nonneg_right hlen (pow_nonneg hx.le _)
    _ = (1 - Real.log s.2) ^ J * s.2 ^ (τ / 2) := by
      rw [hpow 7, mul_right_comm, ← Real.rpow_add hs, mul_comm]
      congr 2
      norm_num
      ring
    _ ≤ _ := hpoly
  have hε : s.2 ^ M ≤ x ^ (4 * k + 16) := by
    rw [hpow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs₁ hM.le
  have h12 : x ^ 12 = s.2 ^ (6 * τ) := by
    rw [hpow]
    congr 1
    norm_num
    ring
  have hb := history_bad_of_powers hx hx₁ hN
    (fun i hi => ⟨(hshield i hi).1.mono hε, (hshield i hi).2.mono hε⟩)
    (fun i hi => by rw [h12]; exact ⟨(hloc i hi).1.trans hε, (hloc i hi).2.trans hε⟩)
  have h2 : x ^ 2 = s.2 ^ τ := by
    rw [hpow]
    norm_num
  rw [← h2, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
