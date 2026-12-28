module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Mean
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Region

/-! Positive association on an arbitrary finite wiring, including the periodic sign law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open PhaseDiagram
open Stiffness.Frozen (Wiring signAt sign_mono Associated average)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : Wiring V E} {J : E → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem sign_increasing (x : Option V) : Monotone fun b => signAt b x := by
  cases x with
  | none => exact monotone_const
  | some i => exact fun _ _ h => sign_mono (h i)

theorem chance_order (G : Wiring V E) (hJ : ∀ e, 0 ≤ J e) (b c : V → Bool) :
    G.chance J b * G.chance J c ≤ G.chance J (b ⊓ c) * G.chance J (b ⊔ c) := by
  simp only [Wiring.chance, boltzmann, div_mul_div_comm, ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (mul_self_nonneg _)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← mul_add, ← mul_add]
  simp only [Wiring.monomial_term]
  have he (x : Option V) : signAt (b ⊓ c) x = min (signAt b x) (signAt c x) ∧
      signAt (b ⊔ c) x = max (signAt b x) (signAt c x) := by
    cases x with
    | none => exact ⟨(min_self _).symm, (max_self _).symm⟩
    | some i => exact ⟨sign_mono.map_min, sign_mono.map_max⟩
  rw [(he _).1, (he _).1, (he _).2, (he _).2]
  exact mul_le_mul_of_nonneg_left (PhaseDiagram.Sign.pair_rearrange _ _ _ _) (hJ e)

theorem associated (G : Wiring V E) (hJ : ∀ e, 0 ≤ J e) :
    Associated (G.chance J) := by
  refine ⟨fun b => (G.chance_pos J b).le, G.sum_chance J, fun f k hf hk => ?_⟩
  have hl := chance_order G hJ
  have h := fkg (μ := G.chance J) (f := fun b => f b - f ⊥) (g := fun b => k b - k ⊥)
    (fun b => (G.chance_pos ..).le) (fun b => sub_nonneg.mpr (hf bot_le))
    (fun b => sub_nonneg.mpr (hk bot_le)) (fun a b hab => sub_le_sub_right (hf hab) _)
    (fun a b hab => sub_le_sub_right (hk hab) _) hl
  rw [Wiring.sum_chance, one_mul] at h
  have h1 (F : (V → Bool) → ℝ) (c : ℝ) :
      (∑ b, G.chance J b * (F b - c)) = average (G.chance J) F - c := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Wiring.sum_chance, one_mul, average]
    exact congrArg (· - c) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have h2 : (∑ b, G.chance J b * ((f b - f ⊥) * (k b - k ⊥))) =
      average (G.chance J) (fun b => f b * k b) - f ⊥ * average (G.chance J) k -
        k ⊥ * average (G.chance J) f + f ⊥ * k ⊥ := by
    have hc := G.sum_chance J
    calc
      _ = ∑ b, (f b * k b * G.chance J b - f ⊥ * (k b * G.chance J b) -
          k ⊥ * (f b * G.chance J b) + f ⊥ * k ⊥ * G.chance J b) :=
        Finset.sum_congr rfl fun b _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hc, mul_one]
        rfl
  rw [h1, h1, h2] at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
