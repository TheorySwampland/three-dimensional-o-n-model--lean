module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Frozen

/-! A bound on the fourth sums of the static observation faces controls the full static
first coefficient, including each column mark and its fourth sums. See positive/pinch.md
(6), (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
  (Flow root quad initialPhase phaseCharge fourthMean)

variable {V : Type} [Fintype V] [DecidableEq V] {K m : ℕ} {Λ : Scale V} {a γ : ℝ}

theorem root_le_fourthMean (x : Fin m → ℝ) : root x ≤ fourthMean x := by
  refine le_of_pow_le_pow_left₀ four_ne_zero (Real.sqrt_nonneg _) ?_
  rw [Low.fourthMean_pow,show 4 = 2*2 from rfl,pow_mul,Low.root_sq,div_pow]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => (1:ℝ)) (fun i => x i^2)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← pow_mul] at h
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (m:ℝ) ≠ 0 := by positivity
    field_simp

omit [Fintype V] [DecidableEq V] in
theorem zone_eq (Λ : Scale V) (k : ℕ) (c : Fin (2^k)) (x : V) :
    x ∈ zone Λ k c ↔ Cut.faceCell (height Λ) k x = c := by rw [Fin.ext_iff]; rfl

omit [Fintype V] [DecidableEq V] in
theorem zone_zero (Λ : Scale V) (x : V) : x ∈ zone Λ 0 0 :=
  (zone_eq Λ 0 (0 : Fin (2^0)) x).mpr (by
    apply Fin.ext
    have h := (Cut.faceCell (height Λ) 0 x).isLt
    simp only [pow_zero] at h
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))

theorem price_dyadic (k : ℕ) (γ : ℝ) :
    ((2:ℝ)^k)^(-γ) = (((1:ℝ)/2)^k)^γ := by
  rw [one_div,inv_pow,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]

theorem initial_sum {F : Flow V K} (hF : F.Symmetric) (step : V × Fin m ≃ Fin K)
    (start : V → Fin m → ℕ) (g : Fin K → ℝ) (Λ : Scale V) (k : ℕ) :
    quad (fun c : Fin (2^k) => size id (initialPhase F step start g) (some (zone Λ k c))) ≤
      phaseCharge (initialPhase F step start g) (Cut.faceCell (height Λ) k) := by
  let X := initialPhase F step start g
  let f := Cut.faceCell (height Λ) k
  have h₁ (c : Fin (2^k)) (u : Fin m) : norm 4 (Low.keep
      (fun _ x => test (some (zone Λ k c)) (id x)) (X u)) = norm 4 (rowPart f c (X u)) := by
    rw [Low.initialPhase_mark hF step start g u f c]
    congr 1
    ext i j
    simp only [Low.keep,of_apply,test,Option.elim_some,id,zone_eq,f,X]
    split_ifs <;> rfl
  have h₂ := Low.quad_root_le (fun u c => norm 4 (rowPart f c (X u)))
  refine le_trans (le_of_eq (congrArg quad (funext fun c => ?_))) (h₂.trans (root_le_fourthMean _))
  exact congrArg root (funext (h₁ c))

/-- The whole set of static inputs for order one from a single family of tests. -/
theorem pinched_one {F : Flow V K} (hF : F.Symmetric) (step : V × Fin m ≃ Fin K)
    (start : V → Fin m → ℕ) (g : Fin K → ℝ) (h : ∀ k, 2^k ≤ Λ.T+1 →
      phaseCharge (initialPhase F step start g) (Cut.faceCell (height Λ) k) ≤ a * ((2:ℝ)^k)^(-γ)) :
    Pinched Λ id (initialPhase F step start g) a γ γ := by
  let X := initialPhase F step start g
  have h₁ (k) (hk : 2^k ≤ Λ.T+1) : quad (fun c : Fin (2^k) =>
      size id X (some (zone Λ k c))) ≤ a * (((1:ℝ)/2)^k)^γ := by
    rw [← price_dyadic]
    exact (initial_sum hF step start g Λ k).trans (h k hk)
  have h₂ (k) (hk : 2^k ≤ Λ.T+1) (c) (hc : c < 2^k) :
      size id X (some (zone Λ k c)) ≤ a * (((1:ℝ)/2)^k)^γ :=
    (Low.le_quad (fun c : Fin (2^k) => size id X (some (zone Λ k c))) ⟨c,hc⟩).trans (h₁ k hk)
  have h₃ : size id X none ≤ a := by
    have h₄ : size id X none = size id X (some (zone Λ 0 0)) := by
      simp only [size,test,id,Option.elim_none,Option.elim_some,zone_zero]
    rw [h₄]
    simpa using h₂ 0 (by simp) 0 (by simp)
  exact ⟨(Low.root_nonneg _).trans h₃,h₃,h₂,h₁,h⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
