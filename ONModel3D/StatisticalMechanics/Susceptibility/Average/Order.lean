module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Reverse

/-! The order estimates for finite propagation and the translated endpoint
used to pay for the extra charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open QuantumFieldTheory.SpinField.NonGaussian

namespace Transfer

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (g : Bridge.Graph V E)
  {F G : V → Reading V} {q a : V → ℝ}

theorem paths_nonneg (n : ℕ) (hG : ∀ x r, 0 ≤ r → 0 ≤ G x r) (x : V) (hq : 0 ≤ q) :
    0 ≤ paths g n G x q := by
  induction n generalizing x q with
  | zero => simp
  | succ n ih =>
    rw [paths_succ, Pi.add_apply, ContinuousMap.add_apply, step_eval]
    refine add_nonneg (hG x q hq) (Finset.sum_nonneg fun y _ => ?_)
    exact mul_nonneg (g.jump_nonneg _ _) (hold_nonneg _ _ hq fun _ hr _ => ih y hr)

theorem paths_mono (n : ℕ) (hq : 0 ≤ q) (h : ∀ x r, 0 ≤ r → r ≤ q → F x r ≤ G x r) (x : V) :
    paths g n F x q ≤ paths g n G x q := by
  induction n generalizing x q with
  | zero => simp
  | succ n ih =>
    simp only [paths_succ, Pi.add_apply, ContinuousMap.add_apply]
    refine add_le_add (h x q hq le_rfl) (step_mono g hq (fun y r hr hr' => ?_) x)
    exact ih hr (fun z s hs hs' => h z s hs (hs'.trans hr')) y

theorem paths_shift (n : ℕ) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hG : ∀ x r, 0 ≤ r → 0 ≤ G x r)
    (h : ∀ x r, 0 ≤ r → r ≤ q → F x r ≤ G x (r+a)) (x : V) :
    paths g n F x q ≤ paths g n G x (q+a) := by
  induction n generalizing x q with
  | zero => simp
  | succ n ih =>
    simp only [paths_succ, Pi.add_apply, ContinuousMap.add_apply, step_eval]
    refine add_le_add (h x q hq le_rfl) (Finset.sum_le_sum fun y _ => ?_)
    refine mul_le_mul_of_nonneg_left (hold_shift x hq ha
      (fun _ hr => paths_nonneg g n hG y hr) ?_) (g.jump_nonneg _ _)
    exact fun _ hr hr' => ih hr (fun z s hs hs' => h z s hs (hs'.trans hr')) y

/-- Any nonnegative supersolution bounds all the partial sums. -/
theorem paths_le (n : ℕ) (hq : 0 ≤ q)
    (hG : ∀ x r, 0 ≤ r → r ≤ q → 0 ≤ G x r)
    (h : ∀ x r, 0 ≤ r → r ≤ q → F x r + step g G x r ≤ G x r) (x : V) :
    paths g n F x q ≤ G x q := by
  induction n generalizing x q with
  | zero => exact hG x _ hq le_rfl
  | succ n ih =>
    rw [paths_succ, Pi.add_apply, ContinuousMap.add_apply]
    refine le_trans (add_le_add le_rfl (step_mono g hq ?_ x)) (h x q hq le_rfl)
    exact fun y _ hr hr' => ih hr
      (fun z s hs hs' => hG z s hs (hs'.trans hr'))
      (fun z s hs hs' => h z s hs (hs'.trans hr')) y

/-- Dominate one endpoint by a translated primitive, then start the path
there and integrate the field at its other end. -/
theorem reverse_le (n : ℕ) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (i : V) {H K : Reading V}
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hK : ∀ r, 0 ≤ r → 0 ≤ K r)
    (h : ∀ r, 0 ≤ r → r ≤ q → H r ≤ hold i K (r+a)) :
    out f (paths g n (put i H)) q ≤ paths g n (load f K) i (q+a) := by
  rw [← reverse, out_apply, out_apply]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (paths_shift g n hq ha ?_ ?_ x)
    (hf x)
  · intro y r hr
    rw [put_apply]
    split
    · exact hold_nonneg i _ hr fun _ hs _ => hK _ hs
    · exact le_rfl
  · intro y r hr hr'
    rw [put_apply, put_apply]
    split
    · exact h _ hr hr'
    · exact le_rfl

end Transfer

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
