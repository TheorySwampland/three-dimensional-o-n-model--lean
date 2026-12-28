module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Cost

/-! Stop at the first vertex of the larger ball. Its radius has
not yet been integrated. The continuation inequality is required
only at a boundary vertex and with the entire larger ball intact. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {R : Rotor V E}
    {A B S : Finset V} {q : V → ℝ} {C δ D : ℝ} {x : V}

def Edge (R : Rotor V E) (S : Finset V) (y : V) : Prop :=
  ∃ x ∉ S, R.base.jump x y ≠ 0

def Fresh (S : Finset V) (q : V → ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ ∀ i ∈ S, q i = 1

private theorem relay (hC : 0 ≤ C) (hB : B ⊆ S)
    (he : ∀ y ∈ S, Edge R S y → ∀ r, Fresh S r → ∀ n,
      D * touch (hole R A) B n y r ≤ C * mass R S y r + δ * R.M y r)
    (n : ℕ) (hx : x ∈ S → Edge R S x) (hq : Fresh S q) :
    D * touch (hole R A) B n x q ≤ C * mass R S x q + δ * touch R S n x q := by
  induction n generalizing x q with
  | zero =>
    simp only [touch,Pi.zero_apply,ContinuousMap.zero_apply,mul_zero,add_zero]
    exact mul_nonneg hC (mass_nonneg R S hq.1 _)
  | succ n ih =>
    by_cases ha : x ∈ S
    · rw [touch_in R n ha]
      exact he x ha (hx ha) q hq (n+1)
    rw [touch_out _ n (fun h => ha (hB h)),touch_out _ n ha,
      mass_step R S hq.1, ite_eq_right ha,zero_add]
    have hs := step_local R x hq.1
      (F := D • touch (hole R A) B n) (G := C • mass R S + δ • touch R S n)
      (fun y hy u hu hv => ih (fun _ => ⟨x,ha,hy⟩)
        ⟨update_nonneg hq.1 x hu, (update_le q x hv).trans hq.2.1,
          fun i hi => (Function.update_of_ne (fun e : i = x => ha (e ▸ hi)) _ _).trans
            (hq.2.2 i hi)⟩)
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,smul_eq_mul] at hs
    exact hs

theorem localize (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hA : A ⊆ S) (hB : B ⊆ S)
    (hv : ∀ r, 0 ≤ r → r ≤ 1 → R.Z r ≤ D * (hole R A).Z r)
    (he : ∀ y ∈ S, Edge R S y → ∀ r, Fresh S r → ∀ n,
      D * touch (hole R A) B n y r ≤ C * mass R S y r + δ * R.M y r)
    (x : V) :
    hit R B x ≤ (∑ y ∈ S, due R x (1+C) y) + δ * hit R S x := by
  rw [due_sum]
  have hn := mul_nonneg hδ (hit_nonneg R S x)
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    exact (hit_le R B x).trans ((le_add_of_nonneg_right
      (mul_nonneg (by positivity) (mass_nonneg R S zero_le_one _))).trans
        (le_add_of_nonneg_right hn))
  rw [ite_eq_right hx, zero_add]
  have hm : mass R A x 1 ≤ mass R S x 1 := by
    rw [mass_eq,mass_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hA
      (fun _ _ _ => endpoint_nonneg R zero_le_one _ _)
  refine ciSup_le fun n => ?_
  have hu := relay hC hB he n (fun h => (hx h).elim) ⟨zero_le_one,le_rfl,fun _ _ => rfl⟩
  refine (restore hv B n x zero_le_one le_rfl).trans ((add_le_add hm hu).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (touch_le_hit R S n x) hδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
