module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Path

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! A translation applied on one side of the spherical pairing induces a
special conformal transformation on the other side. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {n m : ℕ}
  {x : Config 2 n} {y : Config 2 m} {i : Fin 3}

def step (x : Config 2 n) (i : Fin 3) (t : ℝ) := x + t • translation n i

@[simp] theorem step_zero (x : Config 2 n) (i : Fin 3) : step x i 0 = x := by
  simp [step]

theorem step_deriv (x : Config 2 n) (i : Fin 3) :
    HasDerivAt (step x i) (translation n i) 0 := by
  unfold step
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (translation n i)).const_add x)

theorem step_outer (x : Config 2 n) (y : Config 2 m) (i : Fin 3) (t : ℝ) :
    Fin.append (step x i t) (inversion ∘ y) =
    fun j => Fin.append x (inversion ∘ twist y i t) j + t • axis i := by
  funext j
  cases j using Fin.addCases with
  | left j => simp [step, translation]
  | right j => simp [twist, inv_twice, pole]

private theorem scale_twist (Δ : ℝ) (r : Fin m → Fin 2) (hy : Good y)
    (hu : Good (twist y i t)) :
    (hu.word r).scale Δ = multiplier Δ y i t * (hy.word r).scale Δ := by
  change (∏ k, radius (twist y i t k) ^ (2*Δ)) = multiplier Δ y i t *
    ∏ k, radius (y k) ^ (2*Δ)
  rw [multiplier, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_

  have hp : pole (y k) i t ≠ 0 := by
    intro he
    exact hu.2.1 k (by simp [twist, he, inversion])
  have hr := radius_pos hp
  rw [factor, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (radius_pos (hy.2.1 k)) _).ne',
    twist, inv_radius hp, Real.inv_rpow hr.le, Real.rpow_neg hr.le]

theorem Good.joint_right (hx : Good x) (hy : Good y) :
    Function.Injective (Fin.append x (inversion ∘ y)) := by
  have h := inv_injective.comp
    ((hx.word (fun _ => 0)).joint_distinct (hy.word (fun _ => 0)))
  rw [map_append] at h
  have he : inversion ∘ (hx.word (fun _ => 0)).outer = x :=
    funext fun j => inv_twice (x j)
  rw [he] at h
  exact h

theorem inner_step (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (r : Fin m → Fin 2) (hy : Good y)
    (hs : Good (step x i t)) (hu : Good (twist y i t)) :
    ⟪state G Δ l (step x i t), state G Δ r y⟫_ℝ =
      multiplier Δ y i t * ⟪state G Δ l x, state G Δ r (twist y i t)⟫_ℝ := by
  rw [inner_state hc l hs r hy, inner_state hc l hx r hu, pairing_right hc, pairing_right hc]
  have hn := ((hu.word r).scale_pos Δ).ne'
  rw [scale_twist Δ r hy hu] at hn ⊢
  have hm := left_ne_zero_of_mul hn
  dsimp only [Good.word, Word.outer]
  rw [step_outer, shift_spin hc _ (hx.joint_right hu), mul_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ hm, one_mul]

theorem step_state (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (i : Fin 3) :
    HasDerivAt (fun t => state G Δ l (step x i t)) (P G Δ l x i) 0 := by
  have hd : HasFDerivAt (state G Δ l) (fderiv ℝ (state G Δ l) x) (step x i 0) := by
    rw [step_zero]
    exact state_deriv hc l hx
  exact hd.comp_hasDerivAt 0 (step_deriv x i)

theorem twist_state (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (i : Fin 3) :
    HasDerivAt (fun t => multiplier Δ x i t • state G Δ l (twist x i t)) (K G Δ l x i) 0 := by
  have hd : HasFDerivAt (state G Δ l) (fderiv ℝ (state G Δ l) x) (twist x i 0) := by
    rw [twist_zero]
    exact state_deriv hc l hx
  have he := (multiplier_deriv Δ hx i).smul
    (hd.comp_hasDerivAt 0 (twist_deriv hx i))
  rw [multiplier_zero Δ hx i, one_smul, Function.comp_apply, twist_zero] at he
  exact he

theorem adjoint (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (r : Fin m → Fin 2) (hy : Good y) (i : Fin 3) :
    ⟪P G Δ l x i, state G Δ r y⟫_ℝ = ⟪state G Δ l x, K G Δ r y i⟫_ℝ := by
  have h₁ := (step_state hc l hx i).inner ℝ (hasDerivAt_const (0:ℝ) (state G Δ r y))

  have h₂ := (hasDerivAt_const (0:ℝ) (state G Δ l x)).inner ℝ (twist_state hc r hy i)
  rw [inner_zero_right, zero_add] at h₁
  rw [inner_zero_left, add_zero] at h₂
  have ht : Tendsto (step x i) (𝓝 0) (𝓝 x) := by
    simpa using (step_deriv x i).continuousAt.tendsto
  have hu : Tendsto (twist y i) (𝓝 0) (𝓝 y) := by
    simpa using (twist_deriv hy i).continuousAt.tendsto
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually hx.eventually, hu.eventually hy.eventually] with t hs hv
  rw [real_inner_smul_right, inner_step hc l hx r hy hs hv]

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
