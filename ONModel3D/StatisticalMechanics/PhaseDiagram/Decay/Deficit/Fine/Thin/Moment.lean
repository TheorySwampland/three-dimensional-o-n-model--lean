module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Stretch

/-! Subtract the rescaled, dilated stencil. The difference kills the next homogeneous degree as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

open Table.Smooth (box)
open MvPolynomial

def mon (e : Fin 3 → ℕ) (z : Site) : ℝ := ∏ c, (z c : ℝ)^e c

theorem mon_zero (hc : Source.Cancels s l m γ) (e : Fin 3 → ℕ) (he : ∑ c, e c < l) :
    action s γ (mon e) = 0 := by
  let Q := ∏ c, ((X c : MvPolynomial (Fin 3) ℝ)^e c)
  have hq : Q.totalDegree < l := by
    refine ((totalDegree_finsetProd _ _).trans ?_).trans_lt he
    refine sum_le_sum fun c _ => (totalDegree_pow _ _).trans ?_
    simp
  have hh := hc.moment Q hq
  simp only [Q,map_prod,map_pow,eval_X] at hh
  exact hh

theorem cancels_of_mon (ha : ∑ z ∈ box s, |γ z| ≤ m)
    (hm : ∀ e, ∑ c, e c < l → action s γ (mon e) = 0) : Source.Cancels s l m γ := by
  refine ⟨ha,fun P hP => sum_eval_zero _ _ P fun e he => hm e ?_⟩
  have hd := (le_totalDegree he).trans_lt hP
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at hd

theorem mon_twice (e : Fin 3 → ℕ) (z : Site) :
    mon e (twice z) = (2:ℝ)^(∑ c, e c) * mon e z := by
  simp only [mon,twice,Pi.add_apply,← two_mul,Int.cast_mul,Int.cast_ofNat,mul_pow,prod_mul_distrib,
    prod_pow_eq_pow_sum]

theorem action_twice (e : Fin 3 → ℕ) :
    action (2*s) (push s γ twice) (mon e) = (2:ℝ)^(∑ c, e c) * action s γ (mon e) := by
  rw [action_push (fits_twice _)]
  simp only [action,mon_twice,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cancels_twice (hc : Source.Cancels s l m γ) :
    Source.Cancels (2*s) l m (push s γ twice) := by
  refine cancels_of_mon (push_mass (fits_twice _) hc) fun e he => ?_
  rw [action_twice,mon_zero hc e he,mul_zero]

theorem cancels_step (hc : Source.Cancels s l m γ) :
    Source.Cancels (2*s) (l+1) (2*m) (step s l γ) := by
  refine cancels_of_mon (step_mass hc) fun e he => ?_
  rw [action_step,action_twice]
  rcases (Nat.le_of_lt_succ he).eq_or_lt with h|h
  · rw [h,inv_mul_cancel_left₀ (by positivity),sub_self]
  rw [mon_zero hc e h,mul_zero,mul_zero,sub_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end
