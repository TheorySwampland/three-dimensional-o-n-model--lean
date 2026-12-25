module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity.Torus
import Mathlib.Tactic

/-! Without field the mean squares of the predictions are the same on all axes, so the
capacity bound on the tori holds with half of the axial function on every axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (point corner)
open Domination (link)
open LeeYang (prior mean partition)
open Stiffness (Markov.spins Markov.moment Predict.given Predict.overlap)
open scoped InnerProductSpace Topology

variable {N : ℕ+}

section Rotation

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {S : Finset V}
  (A : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)

/-- The common rotation of all spins. -/
def rotated (η : V → Spin N) (x : V) : Spin N := rotateSpin A (η x)

omit [DecidableEq V] in
theorem integral_rotated (F : (V → Spin N) → ℝ) :
    ∫ η, F (rotated A η) ∂prior V N = ∫ η, F η ∂prior V N := by
  let U : (V → Spin N) ≃ₜ (V → Spin N) := Homeomorph.piCongrRight fun _ => rotateSpin A
  have hU : MeasurePreserving U (prior V N) (prior V N) :=
    measurePreserving_pi (fun _ : V => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun _ => rotateSpin A) fun _ => rotateSpin_measurePreserving _
  exact hU.integral_comp U.measurableEmbedding F

omit [DecidableEq V] in
theorem spins_rotated (J : V → V → ℝ) (η : V → Spin N) :
    Stiffness.Markov.spins J 0 (rotated A η) = Stiffness.Markov.spins J 0 η := by
  have h (x : V) : (rotated A η x).val = A (η x).val := rfl
  simp only [Stiffness.Markov.spins, Stiffness.Predict.action, Stiffness.Markov.vectors, h,
    LinearIsometryEquiv.inner_map_map, Pi.zero_apply, inner_zero_left]

theorem given_rotated (F : (V → Spin N) → ℝ) (ξ : V → Spin N) :
    Stiffness.Predict.given J 0 S (fun η => F (rotated A η)) ξ =
      Stiffness.Predict.given J 0 S F (rotated A ξ) := by
  have h (F : (V → Spin N) → ℝ) : Stiffness.Markov.moment J 0 S (fun η => F (rotated A η)) ξ =
      Stiffness.Markov.moment J 0 S F (rotated A ξ) := by
    rw [Stiffness.Markov.moment, Stiffness.Markov.moment]
    refine Eq.trans ?_ (integral_rotated A _)
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    have h1 : rotated A (LayerBridge.Capacity.splice S η ξ) =
        LayerBridge.Capacity.splice S (rotated A η) (rotated A ξ) := by
      funext x
      by_cases hx : x ∈ S <;> simp [rotated, LayerBridge.Capacity.splice, hx]
    dsimp only
    rw [← h1, spins_rotated]
  rw [Stiffness.Predict.given, Stiffness.Predict.given, h F, h fun _ => 1]

/-- The mean squares of the predictions do not depend on the axis. -/
theorem overlap_axis {e e' : SpinSpace N} (he : ‖e‖ = ‖e'‖) (x y : V) :
    Stiffness.Predict.overlap J 0 S (Stiffness.Predict.coord e x) (Stiffness.Predict.coord e y) =
      Stiffness.Predict.overlap J 0 S (Stiffness.Predict.coord e' x)
        (Stiffness.Predict.coord e' y) := by
  let A : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N := (ℝ ∙ (e - e'))ᗮ.reflection
  have hA : A e = e' := Submodule.reflection_sub he
  have hc (x : V) : Stiffness.Predict.coord e x = fun η =>
      Stiffness.Predict.coord e' x (rotated A η) := by
    funext η
    have h1 : (rotated A η x).val = A (η x).val := rfl
    rw [Stiffness.Predict.coord, Stiffness.Predict.coord, h1, ← hA, A.inner_map_map]
  rw [Stiffness.Predict.overlap, hc x, hc y]
  simp only [given_rotated, Stiffness.Predict.overlap, mean]
  congr 1
  refine Eq.trans ?_ (integral_rotated A _)
  exact integral_congr_ae (ae_of_all _ fun η => by
    dsimp only
    rw [spins_rotated])

end Rotation

variable {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The capacity bound on the tori on every axis. -/
theorem torus_capacity_axis (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) {l u : Fin 3 → ℝ} {y : Space} {ψ : Space → ℝ} {O : Set Space}
    (hO : IsOpen O) (hB : {x : Space | ∀ k, l k ≤ x k ∧ x k ≤ u k} ⊆ O) (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (hy : y ∉ closure O) (he : ∀ x ∈ O, ψ x = ‖x - y‖⁻¹) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop, ∀ S : Finset Site,
      (∀ x ∈ S, ∀ k, l k ≤ point R x k ∧ point R x k ≤ u k) → corner R y ∉ S ∧
        ∀ᶠ k in atTop, ∀ e : SpinSpace N, ‖e‖ = 1 → Stiffness.Predict.overlap
          (link β (dyadicProjection k)) 0 (S.image (dyadicProjection k))
            (Stiffness.Predict.coord e (dyadicProjection k (corner R y)))
              (Stiffness.Predict.coord e (dyadicProjection k (corner R y))) ≤
          axial i j ν R / 2 * ((4 * Real.pi)⁻¹ * (∫ x, ‖fderiv ℝ ψ x‖ ^ 2) + ε) := by
  filter_upwards [torus_capacity hN h hij hq hO hB hψ hc hy he hε] with R h1 S hS
  obtain ⟨h2, h3⟩ := h1 S hS
  refine ⟨h2, h3.mono fun k hk e hen => ?_⟩
  have hp (a : Fin N) : ‖e‖ = ‖Domination.pole a‖ := by simp [Domination.pole, hen]
  rw [torusPrediction] at hk
  dsimp only at hk
  rw [← overlap_axis (hp i), ← overlap_axis (hp j)] at hk
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity
end
