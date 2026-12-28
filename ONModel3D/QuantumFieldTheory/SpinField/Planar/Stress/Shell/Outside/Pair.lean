module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Grid

/-!
# Reflections of arbitrary weighted pairs on reciprocal integer meshes
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

open ContactGrid (spinWord spinWord_bounded)
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

namespace Outside

variable {m : ℕ} {n : ℕ → ℕ} {c : Part} {Z : Gap.Local c n}
    {G : ScalarStressKernel 2 (Fin 2)} {p : ℝ} {y : Config 2 (m+1)}

open Plane (Atom bracket)
open Transfer (reflect)

def test (z : Spacing → Spacing) (k : ℕ) (a : Atom) : Observable :=
  spinWord z (mesh k) a.label (grid k a.point)

theorem test_bounded (z : Spacing → Spacing) (k : ℕ) (a : Atom) :
    IsBoundedObservable (test z k a) :=
  spinWord_bounded _ _ _ _

theorem pair_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (k : ℕ) (a b : Atom) :
    reflect (Normal.axis 2) ν.toMeasure (level k) (test z k b) (test z k a) =
      (z (mesh k)).val ^ 4 * spinMoment ν (Fin.append a.label b.label) (joint a b k) := by
  rw [reflect, spinMoment, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  let l : Fin (2 + 2) → Fin 2 := Fin.append a.label b.label
  change _ = (z (mesh k)).val ^ (2 + 2 : ℕ) * ∏ j : Fin (2+2), (σ (joint a b k j)).val (l j)
  have h₁ (i : Fin 2) : l (Fin.castAdd 2 i) = a.label i := Fin.append_left _ _ _
  have h₂ (i : Fin 2) : l (Fin.natAdd 2 i) = b.label i := Fin.append_right _ _ _
  rw [Fin.prod_univ_add]
  simp only [test, spinWord, Finset.prod_mul_distrib, Fin.prod_const,
    joint, Function.comp_apply, Fin.append_left, Fin.append_right, pow_add, h₁, h₂]
  ring

theorem pair_limit (hk : HasSpinKernelLimit ν z K 4) (Δ : ℝ) (a b : Atom) :
    Tendsto (fun k => a.coeff * b.coeff *
      reflect (Normal.axis 2) ν.toMeasure (level k) (test z k b) (test z k a)) atTop
      (𝓝 (bracket (magneticExtension K) Δ (a.push Δ) b)) := by
  rw [Plane.bracket_left, Insertion.Radial.spin, magneticExtension_spin]
  simp only [pair_eq]
  have hsep : Function.Injective (Fin.append (plane 2 ∘ a.point) b.point) := by
    rw [← a.push_outer Δ]
    exact (a.push Δ).magnetic.joint_distinct b.magnetic
  exact (hk _ _ hsep _ mesh_vanishing _ (joint_limit a b)).const_mul _

end Outside


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
