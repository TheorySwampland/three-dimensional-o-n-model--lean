module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Original

/-! The translate of a transposed cut gives the mirror pairing of
the original cut. The equality holds at finite lattice distance,
with respect to the full free Gibbs law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open Wall (Observable vacuum predict)
open Stress.Fixed.Construction.Displacement (coord_le)
open Mixing (reflection)
open Positive.Opposite (turn reverse)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

namespace Axial

def origin (p : ℕ) : Site := Pi.single 2 (2*(p : ℤ))

theorem shift_turn (p : ℕ) (σ : SpinConfiguration 2) :
    turn (shift (origin p) σ) = σ ∘ axisReflection 2 (2*p) := by
  funext x
  refine congrArg σ ?_
  change origin p + Stiffness.Markov.mirror 2 0 x = _
  ext i
  by_cases hi : i = 2
  · subst i
    rw [Pi.add_apply,Stiffness.Markov.mirror_apply]
    simp only [origin,Pi.single_eq_same,axisReflection,update_self]
    ring
  · change origin p i + (update x 2 (2*0 - x 2)) i = _
    simp only [origin,Pi.single_eq_of_ne hi,zero_add,axisReflection,update_of_ne hi]

private theorem displaced (p : ℕ) (F : SpinConfiguration 2 → ℝ) :
    (∫ σ, F (shift (origin p) σ) ∂vacuum) = ∫ σ, F σ ∂vacuum := by
  have hm : MeasurableEmbedding (Stiffness.Markov.reindex (N := 2) (Transfer.move (2*p))) :=
    (Stiffness.Markov.reindex (Transfer.move (2*p))).continuous.measurableEmbedding
      (Function.LeftInverse.injective (Stiffness.Markov.reindex_symm _))
  have he : origin p = Pi.single 2 ((↑((2:ℕ)*p)) : ℤ) := by
    simp [origin]
  rw [he]
  exact (Transfer.preserving _).integral_comp hm F

set_option maxHeartbeats 500000 in
theorem pair {h p : ℕ} (hh : 1 ≤ h) (hp : h < p) (K : Kernel ↥(square h)) :
    (∫ σ, read h K σ * read h (transpose K) (shift (origin p) σ) ∂vacuum) =
      reflection (read h K) (read h K) p := by
  let H : Observable := ⟨fun σ => read h K (shift (-(origin p)) σ),
    (read h K).continuous.comp (continuous_shift _)⟩
  have hd : DependsOn H (square h : Set Site)ᶜ := by
    intro σ τ e
    change read h K (shift (-(origin p)) σ) = read h K (shift (-(origin p)) τ)
    apply read_depends hh K
    intro x hx
    refine e (-(origin p)+x) ?_
    intro hz
    have hu := (coord_le hx 2).2
    have hv : (-(origin p) + x) 2 = 0 := (Finset.mem_filter.mp hz).2
    simp only [origin,Pi.add_apply,Pi.neg_apply,Pi.single_eq_same] at hv
    omega
  have hs (σ : SpinConfiguration 2) : H (shift (origin p) σ) = read h K σ := by
    change read h K (shift (-(origin p)) (shift (origin p) σ)) = _
    refine congrArg (read h K) ?_
    funext x
    exact congrArg σ (add_neg_cancel_left (origin p) x)
  have ht := Wall.pull (A := square h) (read h (transpose K)) H.continuous.measurable hd (Wall.integrable H)
  have hu := Wall.pull (A := square h) (reverse (read h K)) H.continuous.measurable hd (Wall.integrable H)
  have he : transpose (transpose K) = K := rfl
  rw [Opposite.predict_transpose hh (transpose K),he] at ht
  have hv := ht.trans hu.symm
  rw [← displaced p (fun σ => read h (transpose K) σ * H σ),
    ← displaced p (fun σ => reverse (read h K) σ * H σ)] at hv
  refine Eq.trans ?_ (hv.trans ?_)
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [hs,mul_comm]
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    change read h K (turn (shift (origin p) σ)) * H (shift (origin p) σ) = _
    rw [hs,shift_turn,mul_comm]

end Axial
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
