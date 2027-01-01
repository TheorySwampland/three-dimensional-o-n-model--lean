module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Physical
import Mathlib.Tactic.Linarith

/-! Weight every satellite slot by a one-site magnetic mark. The summation variable is the actual exterior alphabet on the distinct sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Filter Finset
open scoped Topology Classical

open UniqueCFT.Rigidity.Arc (Jet)
open Power (shift)
open Recovery.Local (multiply)
variable {n k : ℕ} {X Y I : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem real_vector [Fintype I] (c : I → ℝ) (x : I → Values n X) :
    vector (fun i => algebraMap ℝ (Jet ℂ n) (c i)) x = ∑ i, c i • x i := by
  refine expand_ext fun f => ?_
  rw [evaluate_vector]
  simp only [evaluate,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,
    smul_eq_mul,Finset.sum_smul,Finset.mul_sum,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,smul_smul]
  rw [sum_comm]

variable {q : ℕ} {A : Type} [Fintype A] {s : Fin q → Site}

def numbering (hs : Function.Injective s) : Fin q ≃ ↥(extentOf s) :=
  Equiv.ofBijective (ticket s) ⟨fun _ _ h => hs (congrArg Subtype.val h),fun y => by
    obtain ⟨i,_,hi⟩ := mem_image.mp y.property
    exact ⟨i,Subtype.ext hi⟩⟩

theorem tail_reading (hs : Function.Injective s)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin (q+1) => X) Y)
    (v : Values n X) (x : A → Values n X) (c : Fin q → A → ℝ)
    (T : Values n (Y →L[ℝ] ℝ)) (z : Letter.Pattern A → Jet ℂ n)
    (ht : ∀ y : ↥(extentOf s) → A,
      pair T (multiply n f (Fin.cons v (fun i => x (y (ticket s i))))) =
        z ⟨extentOf s,y⟩) :
    pair T (multiply n f (Fin.cons v (fun i => ∑ a, c i a • x a))) =
      test (fun y : ↥(extentOf s) → A => ∏ i, c i (y (ticket s i))) z := by
  simp_rw [← real_vector]
  rw [tail_vector f (fun i a => algebraMap ℝ (Jet ℂ n) (c i a)) (fun _ => x),
    pair_vector,test]
  symm
  refine Fintype.sum_equiv ((numbering hs).symm.arrowCongr (Equiv.refl A)) _ _
    (fun y => ?_)
  rw [map_prod,← ht]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
