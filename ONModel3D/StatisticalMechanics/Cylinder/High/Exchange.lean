module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Margin
import Mathlib.Tactic

/-! Averaging the one-pair exchange over two independent endpoint spins controls
the logarithmic increment of the conditional densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open LeeYang (mean prior partition)
open Stiffness
open Stiffness.Markov (outer spins moment continuous_outer continuous_spins bridge cost load off rest vectors)
open LayerBridge.Capacity (splice)

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {H : V → SpinSpace N}
  {S A B U : Finset V} {x y : V} {D M : ℝ}

theorem product_integral (B : Finset V) {f g : (V → Spin N) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ η τ, f (splice B η τ) = f τ) (h₂ : ∀ η τ, g (splice B η τ) = g η) :
    (∫ τ, f τ * g τ ∂prior V N) = (∫ τ, f τ ∂prior V N) * ∫ η, g η ∂prior V N := by
  rw [Markov.integral_splice B (hf.fun_mul hg)]
  simp only [h₁, h₂, integral_const_mul, integral_mul_const]

theorem marginal_product (hJ : ∀ x y, J x y = J y x) (hU : U = S ∪ A ∪ B) (σ : V → Spin N) :
    (∫ τ, Real.exp (outer J H U (splice (S ∪ A) τ σ)) *
        Real.exp (outer J H U (splice (S ∪ B) τ σ)) ∂prior V N) =
      Real.exp (outer J H (S ∪ A) σ) * Real.exp (outer J H (S ∪ B) σ) := by
  have h₁ : S ∪ A ⊆ U := fun x hx => hU.symm ▸ Finset.mem_union_left B hx
  have h₂ : S ∪ B ⊆ U := fun x hx => by simp only [hU, Finset.mem_union] at hx ⊢; tauto
  rw [← integrate_outer hJ h₁, ← integrate_outer hJ h₂]
  refine product_integral B (continuous_part _ _ _ _ _) (continuous_part _ _ _ _ _) ?_ ?_
  · intro η τ
    refine congrArg Real.exp (outer_congr hJ fun x hx => ?_)
    by_cases ha : x ∈ S ∪ A
    · simp [splice,ha]
    have hb : x ∈ B := (Finset.mem_union.mp (hU ▸ hx)).resolve_left ha
    simp [splice, hb]
  · intro η τ
    refine congrArg Real.exp (outer_congr hJ fun x _ => ?_)
    by_cases hb : x ∈ B <;> simp [splice,hb]

theorem crossed (hJ : ∀ x y, J x y = J y x) (hU : U = S ∪ A ∪ B) (hBA : Disjoint B A)
    (σ τ : V → Spin N) :
    outer J H U (splice S (splice B σ τ) σ) +
      outer J H U (splice S (splice B τ σ) σ) =
    outer J H U (splice (S ∪ A) τ σ) + outer J H U (splice (S ∪ B) τ σ) := by
  refine congrArg₂ (· + ·) (outer_congr hJ fun x hx => ?_) (outer_congr hJ fun x _ => ?_)
  · by_cases hb : x ∈ B
    · have ha := Finset.disjoint_left.mp hBA hb
      simp [splice,hb,ha]
    have ht := (Finset.mem_union.mp (hU ▸ hx)).resolve_right hb
    simp only [splice, ite_eq_left ht, ite_eq_right hb, ite_self]
  · by_cases hb : x ∈ B <;> simp [splice,hb]

theorem increment_bound (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hU : U = S ∪ A ∪ B) (hAS : Disjoint A S) (hBS : Disjoint B S) (hBA : Disjoint B A)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, J x y = 0)
    (hs : ∀ x ∉ U, (∀ z ∈ A, J x z = 0) ∨ ∀ z ∈ B, J x z = 0) (σ : V → Spin N) :
    outer J H U σ + outer J H S σ - (outer J H (S ∪ A) σ + outer J H (S ∪ B) σ) ≤
      cost J U A B * bridge J H U A B σ := by
  have hoff : ∀ x y, off J (U : Set V) x y = off J (U : Set V) y x := fun x y => by
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [Markov.off,hx,hy,hJ x y]
  have hsU : S ⊆ U := fun x hx => by simp [hU,hx]
  let K := Real.exp (cost J U A B * bridge J H U A B σ)
  have hc (τ : V → Spin N) :
      Real.exp (outer J H U σ) * Real.exp (outer J H U (splice S τ σ)) ≤
        K * (Real.exp (outer J H U (splice (S ∪ A) τ σ)) *
          Real.exp (outer J H U (splice (S ∪ B) τ σ))) := by
    have hk := Predict.hasPathBound (N := N) hoff (Markov.off_nonneg hJ0 _)
    have hu := (abs_le.mp (Markov.outer_exchange (h := H) hJ hJ0 hk hU hAS hBS hBA
      hAB hs σ σ τ)).2
    rw [show splice S σ σ = σ by funext x; simp [splice], crossed hJ hU hBA] at hu
    unfold K
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hu)
  rw [sub_le_iff_le_add, ← Real.exp_le_exp]
  rw [Real.exp_add, Real.exp_add, Real.exp_add, ← integrate_outer hJ hsU,
    ← marginal_product hJ hU, ← integral_const_mul, ← integral_const_mul]
  exact integral_mono (Markov.integrable_prior (continuous_const.mul (continuous_part _ _ _ _ _)))
    (Markov.integrable_prior (continuous_const.mul ((continuous_part _ _ _ _ _).mul
      (continuous_part _ _ _ _ _)))) hc

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
