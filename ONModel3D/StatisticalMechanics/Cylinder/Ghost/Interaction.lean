module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Action
import Mathlib.Tactic

/-! The full field polynomial and the exact directed-edge cost. This sum
also covers small tori with repeated edges and loops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open MeasureTheory MvPolynomial
open Projection (Poly ev visible outside mem_outside ev_sum ev_add)
open FixedCenter.Large.Sign (hiddenPoly loadPoly ev_hiddenPoly ev_loadPoly)
open QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign (interaction interaction_symm action action_split)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

def full (N : ℕ+) (β : ℝ) (p : Site →+ T) (h : ℝ) : Poly T N :=
  hiddenPoly 0 (interaction β p) + loadPoly 0 (fun _ => h) + potential N β p

theorem ev_full (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) :
    ev (full N β p h) σ = action β p h σ := by
  have ho : outside (0:Fin N) 0 = Finset.univ.erase 0 := by
    ext k
    simp [mem_outside]
  rw [full, potential, ev_add, ev_add, ev_hiddenPoly, ev_loadPoly, ev_sum, ho, action_split]
  simp only [ev_hiddenPoly]
  rfl

theorem sum_interaction (β : ℝ) (p : Site →+ T) (f : T → T → ℝ) :
    ∑ i, ∑ j, interaction β p j i * f i j =
      β * ∑ i, ∑ d : Fin 3, (f i (i + p (Pi.single d 1)) + f (i + p (Pi.single d 1)) i) := by
  let g (i j : T) := ∑ d : Fin 3, (if i + p (Pi.single d 1) = j then β else 0) * f i j
  let u (i j : T) := ∑ d : Fin 3, (if i + p (Pi.single d 1) = j then β else 0) * f j i
  have he (i j : T) : interaction β p j i * f i j = g i j + u j i := by
    rw [interaction_symm β p j i]
    simp only [interaction, g, u, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
  have hg (i : T) : ∑ j, g i j = β * ∑ d : Fin 3, f i (i + p (Pi.single d 1)) := by
    unfold g
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  have hu (i : T) : ∑ j, u i j = β * ∑ d : Fin 3, f (i + p (Pi.single d 1)) i := by
    unfold u
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  simp only [he, Finset.sum_add_distrib, hg]
  rw [Finset.sum_comm (f := fun i j => u j i)]
  simp only [hu, ← Finset.mul_sum, mul_add]

theorem interaction_cost (β : ℝ) (p : Site →+ T) {P : T → T → ℝ}
    (hP : ∀ i j, P i j = P j i) (u : T → ℝ) :
    ∑ i, ∑ j, interaction β p j i * (P i j * (u i ^ 2 - u i * u j)) =
      β * ∑ i, ∑ d : Fin 3, P i (i + Spectrum.step p d) * (u i - u (i + Spectrum.step p d)) ^ 2 := by
  rw [sum_interaction]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_)
  rw [hP _ i]
  unfold Spectrum.step
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
