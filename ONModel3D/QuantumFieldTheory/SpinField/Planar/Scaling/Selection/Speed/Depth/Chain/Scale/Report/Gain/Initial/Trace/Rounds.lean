module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Iteration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Rounds

/-! Iterate the mixed washing step with a single correlation exponent for all finite chains. The comparison endpoint may be stationary throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Critical Finset Filter MeasureTheory NonGaussian Reference StatisticalMechanics Meet
open Meet.Reading (project record)
open Recovery.Letter (Sensor Word)
open Reflect.Readout (Reads Separated Represents flag)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

theorem wash_rounds : ∃ γ : ℝ, 2 < γ ∧ γ < 3 ∧ ∀ y v : ℝ, 0 < y → y ≤ 1/4 → v ≤ (γ-2)*y/20 →
    ∀ (C ε : ℝ) (J M m : ℕ), 1 ≤ C → 0 ≤ ε → 1 ≤ M → 4*(M:ℝ) ≤ (γ-2)*y/4*m →
    2*ε*m ≤ (γ-2)*y/200 → ∃ δ > (0:ℝ), δ ≤ 1 ∧
      ∀ ν : ProbabilityMeasure Ω, IsFreeBoundaryState betaChi ν →
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] (e : A ≃ A)
        (p q : ℕ → Letters A) (d : ℝ) (n r R K : ℕ), 0 < d → d ≤ δ →
        (∀ i ≤ m*K, (ReadLimit ν e (p i) ∨ (Inversion e (p i) ∧
          Separated (p i) d (y/2) (5*(M:ℝ)))) ∧ ReadLimit ν e (q i)) →
        1 ≤ n → n ≤ r → (2*(n:ℝ)+1)^3 ≤ C*(1-Real.log d)^J → d^(-y) ≤ 2*(r:ℝ)+1 →
        (∀ i ≤ m*K, (record (p i) (q i) (box n)).moment 2 ≤ C*(1-Real.log d)^J*d^2) →
        (∀ t < m, ∀ i ≤ t*K,
          Round p q d y v C ((γ-2)*y/200+2*ε*(t:ℝ)) ε n r R K M i) →
        badMass (record (p 0) (q 0) (box n)) (d^((γ-2)*y/200)) ≤ d^(2*M) := by
  obtain ⟨γ,hγ,hγ',h⟩ := Trace.wash_stage
  refine ⟨γ,hγ,hγ',?_⟩
  intro y v hy hy' hv C ε J M m hC hε hM hpay hεm
  let b := (γ-2)*y
  have hb : 0 < b := mul_pos (by linarith only [hγ]) hy
  have hb₁ : b ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show γ-2 ≤ 1 by linarith only [hγ']) hy.le
    unfold b
    linarith only [this,hy']
  obtain ⟨δ₁,hδ₁,hδ₁',hw⟩ := h y v hy hb₁ hv C J M hC hM
  obtain ⟨δ₂,hδ₂,_,ha⟩ := absorb_log (4*C^2) J (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨δ₃,hδ₃,_,hc⟩ := absorb_log 2 0 (show 0 < b/4 by positivity)
  refine ⟨min (min δ₁ (1/4)) (min δ₂ δ₃),by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans hδ₁'),?_⟩
  intro ν hν A _ _ _ e p q d n r R K hd hdδ hread hn hnr hlog hr hmom hround
  have hd₁ := hdδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hd₂ := hdδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd₃ : d ≤ 1 := hd₂.trans (by norm_num)
  have ht := hc d hd (hdδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [pow_zero,mul_one] at ht
  let B (i : ℕ) (u : ℝ) := badMass (record (p i) (q i) (box n)) (d^u)
  have hB₀ (i : ℕ) (u : ℝ) : 0 ≤ B i u := sum_nonneg fun y _ =>
    div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) zero_le_two
  refine wash_iteration (c := b/4) (τ := b/200) (ε := ε) (m := m) (J := K) hd hd₂ hM
    (by linarith only [ht]) hpay B (fun i u => badMass_le_one _ _ _ _) fun t htm i hi => ?_
  have hle {j : ℕ} (hj : j ≤ K) : i+j ≤ m*K := by
    have h₁ : (t+1)*K ≤ m*K := Nat.mul_le_mul_right K htm
    rw [Nat.add_mul,one_mul] at h₁
    omega
  have hi' : i ≤ m*K := hle (j := 0) (Nat.zero_le K)
  have htm' : 2*ε*((t:ℝ)+1) ≤ b/200 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hεm
    exact_mod_cast htm
  have hε₂ : (b/200+2*ε*(t:ℝ))+2*ε ≤ b/100 := by linarith only [htm']
  have hcast : b/200+2*ε*((t+1:ℕ):ℝ) = (b/200+2*ε*(t:ℝ))+2*ε := by push_cast; ring
  obtain ⟨O,s,E,hthin,hs,hE,harea⟩ := hround t htm i hi
  let W := ⨆ j : Fin (K+1), badMass (record (p (i+j)) (q (i+j)) (box n))
    (d^((b/200+2*ε*(t:ℝ))+2*ε))
  have hW : 0 ≤ W := Real.iSup_nonneg fun j => hB₀ _ _
  have hW' : W ≤ C*(1-Real.log d)^J*d^2/(d^((b/200+2*ε*(t:ℝ))+2*ε))^2 := ciSup_le fun j =>
    (badMass_moment _ (Real.rpow_pos_of_pos hd _)).trans (div_le_div_of_nonneg_right
      (hmom _ (hle (Nat.le_of_lt_succ j.isLt))) (sq_nonneg _))
  have hO : chance (p i) (box R) O + chance (q i) (box R) O ≤ d^(1/2:ℝ) :=
    small_ring hd hd₃ hC hM hy' hb₁ hv hε₂ rfl
      (ha d hd (hdδ.trans ((min_le_right _ _).trans (min_le_left _ _)))) hW' harea
  have hf := hw ν hν e (p i) (q i) d (hread i hi').1 (Or.inl (hread i hi').2) hd hd₁
    (b/200+2*ε*(t:ℝ)) ε (by positivity) hε hε₂ n r R hn hnr hlog hr O s E W hthin hs hE hW
    (by linarith only [hO,chance_nonneg (q i) O]) (by linarith only [hO,chance_nonneg (p i) O]) harea
  rw [hcast]
  refine hf.trans_eq ?_
  congr 1
  rw [← Real.rpow_natCast]
  push_cast
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
