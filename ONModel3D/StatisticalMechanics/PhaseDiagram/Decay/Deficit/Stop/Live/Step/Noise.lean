module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Step.Tail

/-! A single additional martingale summand costs at most the square
function on the original stopped path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m t : ℕ} {F : Flow V K}
  {site : Fin K → V} {γ : Fin K → ℝ} {s : V → ℕ} {start : V → Fin m → ℕ}

namespace Flow

omit [Fintype V] [DecidableEq V] in
theorem last_noise {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (ht : F.τ ≤ t + 1) (B : Fin K → Matrix X Y ℝ) (hB : ∀ k : Fin K, F.τ ≤ k.val → B k = 0) :
    norm 2 (∑ k, (F.tail t).θ k • B k) ≤ norm 2 (noiseRows F.θ B) := by
  have hz (k : Fin K) (hk : k.val ≠ t) : (F.tail t).θ k • B k = 0 := by
    by_cases h : k.val < t
    · simp [tail,h]
    · simp [hB k (by omega)]
  by_cases h : t < K
  · let i : Fin K := ⟨t,h⟩
    have hi : (F.tail t).θ i = F.θ i := ite_eq_right (lt_irrefl _)
    rw [sum_eq_single i (fun k _ hk => hz _ (fun he => hk (Fin.ext he)))
      (fun hn => False.elim (hn (mem_univ i))),hi]
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg 2 _) ?_
    rw [norm_two_sq,norm_two_sq,Fintype.sum_prod_type]
    exact single_le_sum (f := fun k => ∑ x, ∑ y, noiseRows F.θ B (k,x) y ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  · rw [sum_eq_zero fun k _ => hz _ (by omega),Schatten.norm_zero (by norm_num : (1:ℝ) < 2)]
    exact norm_nonneg _ _

theorem last_three (ht : F.τ ≤ t+1) (s : V → ℕ) (I : V → Prop) :
    norm 2 (keep (fun x _ => I x) ((F.tail t).noiseThree s)) ≤
      norm 2 (keep (fun p _ => I p.2) (rowsThree F s)) := by
  let B (k : Fin K) := keep (fun x _ => I x) (coefThree F s k)
  have hB (k : Fin K) (hk : F.τ ≤ k.val) : B k = 0 := by
    ext x c
    simp [B,keep,coefThree,on,hk.not_gt]
  refine (le_of_eq ?_).trans ((last_noise ht B hB).trans_eq ?_)
  · refine congrArg (norm 2) (Matrix.ext fun x p => ?_)
    rw [Matrix.sum_apply]
    simp only [keep,noiseThree,B,coefThree,of_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases hx : I x
    · simp only [hx,ite_true]
      exact sum_congr rfl fun k _ => by
        rw [show (F.tail t).on = F.on from rfl,show (F.tail t).third = F.third from rfl]
        ring
    · simp [hx]
  · refine congrArg (norm 2) (Matrix.ext fun p c => ?_)
    simp only [B,noiseRows,keep,rowsThree,of_apply]
    split_ifs <;> simp

theorem last_rest (ht : F.τ ≤ t+1) (γ : Fin K → ℝ) (site : Fin K → V) (s : V → ℕ)
    (I : V → Prop) :
    norm 2 (∑ k, (F.tail t).θ k • keep (fun _ y => I y) (coefRest (F.tail t) γ site s k)) ≤
      norm 2 (noiseRows F.θ fun k => keep (fun _ y => I y) (coefRest F γ site s k)) := by
  have he (k : Fin K) : coefRest (F.tail t) γ site s k = coefRest F γ site s k := by
    ext x y
    rw [coefRest,coefRest,show (F.tail t).on = F.on from rfl,
      show (F.tail t).second = F.second from rfl,
      show (F.tail t).three 0 = F.three 0 by funext a b c; simp [tail]]
  simp only [he]
  refine last_noise ht _ fun k hk => ?_
  ext x y
  simp [keep,coefRest,on,hk.not_gt]

end Flow

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
