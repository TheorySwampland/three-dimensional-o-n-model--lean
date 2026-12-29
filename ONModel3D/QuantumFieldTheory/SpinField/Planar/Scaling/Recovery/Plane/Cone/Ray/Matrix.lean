module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Translate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A heat-regularized matrix element that vanishes at distant independent
translations of its endpoints already vanishes at the unshifted endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

open Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Light.Plane (family Whole)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (U : Ultrafilter ℕ) (i : Fin 2) (s : Bool)
variable {l r : ℕ → ℕ}

theorem matrix (hl : Tendsto l U atTop) (hr : Tendsto r U atTop)
    (x y : Ambient ν U) (B : Ambient ν U →L[ℂ] Ambient ν U) (N : ℕ)
    (hz : ∀ p, Far U l N p → ∃ M : ℕ, ∀ q, Far U r M q →
      ⟪move hν U i s p (smooth hν U l x),B (move hν U i s q (smooth hν U r y))⟫ = 0) :
    ⟪smooth hν U l x,B (smooth hν U r y)⟫ = 0 := by
  refine vanish hν U i s hl x (norm_nonneg (B (smooth hν U r y)))
    (f := fun z => ⟪z,B (smooth hν U r y)⟫) (fun _ _ => inner_add_left _ _ _) ?_ N ?_
  · intro z
    exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
  intro p hp
  obtain ⟨M,hm⟩ := hz p hp
  let u := move hν U i s p (smooth hν U l x)
  refine vanish hν U i s hr y (mul_nonneg (norm_nonneg u) (norm_nonneg B))
    (f := fun z => ⟪u,B z⟫) (fun z w => by rw [map_add,inner_add_right]) ?_ M hm
  intro z
  refine (norm_inner_le_norm u (B z)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (B.le_opNorm z) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end
