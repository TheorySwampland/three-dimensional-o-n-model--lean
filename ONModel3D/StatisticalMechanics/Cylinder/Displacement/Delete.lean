module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Incident

/-! Cancellation of the incident terms outside the selected site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory Filter
open Stiffness
open Stiffness.Mark
open FixedCenter.Large.Wick (signed energy)
open LeeYang (mean prior partition)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
variable {J : V → V → ℝ} {H : V → SpinSpace N} {f ℓ q a : V → ℝ}
variable {u v : SpinSpace N} {E : Axes N}
variable {F G : (V → Spin N) → ℝ} {A B : Finset V} {C D : ℝ}

theorem action_difference (hs : ∀ i j, J i j = J j i) (H : V → SpinSpace N)
    (i : V) {σ τ : V → Spin N} (he : ∀ j, j ≠ i → σ j = τ j) :
    spinAction J H σ - spinAction J H τ =
      incident J H i σ - incident J H i τ := by
  let f (x y : V) := J x y * ⟪(σ x).val,(σ y).val⟫_ℝ -
    J x y * ⟪(τ x).val,(τ y).val⟫_ℝ
  have hf (x y : V) : f x y =
      (if x = i then f i y else 0) + (if y = i then f i x else 0) := by
    by_cases hx : x = i <;> by_cases hy : y = i
    · subst x; subst y
      simp [f,norm_eq_of_mem_sphere]
    · subst x
      simp only [ite_true,ite_eq_right hy,add_zero]
    · subst y
      simp only [ite_true,ite_eq_right hx,zero_add,f]
      rw [hs x,real_inner_comm (σ i).val,real_inner_comm (τ i).val]
    · simp only [ite_eq_right hx,ite_eq_right hy,f,he x hx,he y hy,sub_self,add_zero]

  have hp : (∑ x, ∑ y, f x y) = (∑ y, f i y) + ∑ x, f i x := by
    calc
      _ = ∑ x, ∑ y, ((if x = i then f i y else 0) + (if y = i then f i x else 0)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hf x y
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        simp
  have hu : (∑ x, (⟪H x,(σ x).val⟫_ℝ - ⟪H x,(τ x).val⟫_ℝ)) =
      ⟪H i,(σ i).val⟫_ℝ - ⟪H i,(τ i).val⟫_ℝ := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [he j hj, sub_self]) (by simp)]
  simp only [f, Finset.sum_sub_distrib] at hp
  rw [Finset.sum_sub_distrib] at hu
  unfold spinAction action vectors incident
  linarith only [hp, hu]

theorem remove_weight (hs : ∀ i j, J i j = J j i) (H : V → SpinSpace N) (i : V)
    {σ τ : V → Spin N} (he : ∀ j, j ≠ i → σ j = τ j) :
    remove J H i σ * Real.exp (spinAction J H σ) =
      remove J H i τ * Real.exp (spinAction J H τ) := by
  rw [remove,remove,← Real.exp_add,← Real.exp_add]
  exact congrArg Real.exp (by linarith only [action_difference hs H i he])

theorem joint_off (hs : ∀ i j, J i j = J j i) (H : V → SpinSpace N) (E : Axes N)
    (i : V) (hF : ∀ σ τ, (∀ j, j ≠ i → σ j = τ j) → F σ = F τ)
    {σ τ : V → Spin N} (he : ∀ j, j ≠ i → σ j = τ j) :
    joint J H E (fun η => F η * remove J H i η) σ =
      joint J H E (fun η => F η * remove J H i η) τ := by
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun z _ => ?_
  have ht (j : V) (hj : j ≠ i) :
      mirror E.q z (mirror E.p s σ) j = mirror E.q z (mirror E.p s τ) j := by
    simp only [mirror,he j hj]
  dsimp only
  rw [hF _ _ ht,mul_assoc,mul_assoc,remove_weight hs H i ht]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
