module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Column

/-! The two frame derivatives of a stress component. Transport of the
first index contributes a divergence, and the second index supplies the
local Jacobian acting on the translation charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux

open QFTInfra.CFT Insertion.Radial

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x : Config 2 n} {u : Point 2}

theorem correlator_expansion (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (hu : u ∈ transition) (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) :
    correlator G Δ i l A u x = ∑ a, ∑ b, A a b * physical G Δ i l x b a u := by
  have h := entry_expansion hg.stress (Fin.cons i l)
    (double_distinct (transition_inside hu).1 (transition_inside hu).2 hx) A
  simp only [physical_eq]
  simp only [Fin.comp_cons] at h
  rw [correlator, h]
  simp only [Finset.mul_sum, mul_left_comm (radialFactor Δ x)]

private theorem mul_unit (R : Tensor) (a b j k : Fin 3) :
    (R * (Matrix.single a b 1 : Tensor)) j k = if k = b then R j a else 0 := by
  by_cases h : k = b
  · subst k
    simp only [Matrix.mul_single_apply_same, mul_one, ite_true]
  simp [h]

private theorem unit_mul (R : Tensor) (a b j k : Fin 3) :
    ((Matrix.single a b 1 : Tensor) * R) j k = if j = a then R b k else 0 := by
  by_cases h : j = a
  · subst j
    simp only [Matrix.single_mul_apply_same, one_mul, ite_true]
  simp [h]

theorem correlator_frame (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (hu : u ∈ transition) (i : Fin 2) (l : Fin n → Fin 2) (R : Tensor) (a b : Fin 3) :
    correlator G Δ i l (R * (Matrix.single a b 1 : Tensor) - (Matrix.single a b 1 : Tensor) * R) u x =
      (∑ t, R t a * physical G Δ i l x b t u) -
        ∑ t, R b t * physical G Δ i l x t a u := by
  rw [correlator_expansion hg hx hu]
  simp only [Matrix.sub_apply, mul_unit, unit_mul, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

theorem transport_identity (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (hu : u ∈ transition) (i : Fin 2) (l : Fin n → Fin 2) (a b : Fin 3)
    (v : Point 2 → Point 2) (R : Tensor) (σ : ℝ)
    (hr : ∀ j k, R j k = -R k j)
    (hv : ∀ j k, jac v u j k = R j k + if j = k then σ else 0) :
    fderiv ℝ (physical G Δ i l x b a) u (v u) + 3 * σ * physical G Δ i l x b a u +
      correlator G Δ i l (R * (Matrix.single a b 1 : Tensor) - (Matrix.single a b 1 : Tensor) * R) u x =
      transport v (physical G Δ i l x b) a u +
        ∑ t, jac v u t b * physical G Δ i l x t a u := by
  have h₀ (j : Fin 3) : R j j = 0 := by linarith only [hr j j]
  have h₁ : (∑ t, R a t * physical G Δ i l x b t u) =
      -(∑ t, R t a * physical G Δ i l x b t u) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [hr a t, neg_mul]
  have h₂ : (∑ t, R t b * physical G Δ i l x t a u) =
      -(∑ t, R b t * physical G Δ i l x t a u) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [hr t b, neg_mul]
  rw [correlator_frame hg hx hu]
  simp only [transport, hv, h₀, zero_add, ite_true, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, nsmul_eq_mul, Nat.cast_ofNat,
    h₁, h₂]
  ring

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
