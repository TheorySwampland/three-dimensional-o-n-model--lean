module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.First
import Mathlib.Tactic.Linarith

/-! A static third cumulant with a gain larger than one quarter on every label. Both
orientations of the single-slot unfolding are included in `startThree`. See
positive/creation.md (6) and positive/pinch.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
  (Flow root quad initThree startThree phaseCharge)

variable {V : Type} [Fintype V] [DecidableEq V] {K m : ℕ} {Λ : Scale V} {a γ θ : ℝ}

/-- The price of counting the cells in a fourth sum. -/
theorem quad_cells {k : ℕ} {f : Fin (2^k) → ℝ} (hγ : γ + 1/4 ≤ θ) (ha : 0 ≤ a)
    (hf : ∀ c, 0 ≤ f c) (h : ∀ c, f c ≤ a * (((1:ℝ)/2)^k)^θ) :
    quad f ≤ a * (((1:ℝ)/2)^k)^γ := by
  let q : ℝ := (1/2)^k
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h₁ : ((2^k : ℕ):ℝ) = q^(-1:ℝ) := by
    rw [Real.rpow_neg_one]; simp [q]
  refine Low.quad_le (by positivity) ((sum_le_sum fun c _ => pow_le_pow_left₀ (hf c) (h c) 4).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,h₁,mul_pow,mul_pow,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change q^(-1:ℝ) * (q^θ)^4 ≤ (q^γ)^4
  rw [← Real.rpow_mul_natCast hq.le,← Real.rpow_mul_natCast hq.le,← Real.rpow_add hq]
  exact Real.rpow_le_rpow_of_exponent_ge hq hq1 (by push_cast; linarith)

theorem size_initThree_le (F : Flow V K) (I : Option (Set V)) :
    size Prod.fst (fun _ : Fin m => initThree F) I ≤ startThree F (test I) := by
  exact (Low.root_const_le (norm_nonneg _ _)).trans (le_add_of_nonneg_left (norm_nonneg _ _))

theorem pinched_two (F : Flow V K) (m : ℕ) (hγ : γ + 1/4 ≤ θ)
    (h₀ : startThree F (test none) ≤ a)
    (h : ∀ k, 2^k ≤ Λ.T+1 → ∀ c < 2^k,
      startThree F (test (some (zone Λ k c))) ≤ a * (((1:ℝ)/2)^k)^θ) :
    Pinched Λ Prod.fst (fun _ : Fin m => initThree F) a θ γ := by
  have ha := (Low.startThree_nonneg _).trans h₀
  refine ⟨ha,(size_initThree_le F _).trans h₀,fun k hk c hc => (size_initThree_le F _).trans
    (h k hk c hc),fun k hk => ?_,fun k hk => ?_⟩
  · exact quad_cells hγ ha (fun _ => Low.root_nonneg _)
      fun c => (size_initThree_le F _).trans (h k hk c c.isLt)
  · rw [price_dyadic]
    refine (Low.phaseCharge_three F _).trans (quad_cells hγ ha
      (fun _ => Low.startThree_nonneg _) fun c => ?_)
    have h₁ : (fun x => Cut.faceCell (height Λ) k x = c) = test (some (zone Λ k c)) :=
      funext fun x => propext (zone_eq Λ k c x).symm
    rw [h₁]
    exact h k hk c c.isLt

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
