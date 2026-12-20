module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactDensity
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! Move any two distinct insertions to the first two positions, with
their labels. This transfers the contact limit from the front pair to
every pair of slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationTestCLM rotationTestCLM_apply)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)} {n : ℕ}

theorem permute_pair {i j u v : Fin n} (hij : i ≠ j) (huv : u ≠ v) :
    ∃ π : Equiv.Perm (Fin n), π u = i ∧ π v = j := by
  let e := Equiv.swap u i
  have he : e u = i := Equiv.swap_apply_left _ _
  have hn : u ≠ e.symm j := by
    intro h
    exact hij (he.symm.trans ((congrArg e h).trans (e.apply_symm_apply _)))
  refine ⟨e * Equiv.swap v (e.symm j),?_,?_⟩
  · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne huv hn,he]
  · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.apply_symm_apply]

def reorderTest (π : Equiv.Perm (Fin n)) (f : Test 2 n) : Test 2 n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.piCongrLeft (R := ℝ) (fun _ : Fin n => Point 2) π.symm).symm f

theorem reorderTest_apply (π : Equiv.Perm (Fin n)) (f : Test 2 n) (x : Config 2 n) :
    reorderTest π f x = f (x ∘ π.symm) := rfl

theorem JointConvergence.contact_reorder (h : JointConvergence ν a M L)
    (l : Fin n → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (π : Equiv.Perm (Fin n)) (i j : Fin n) (s : ℕ) (f : Test 2 n) :
    contactDefect M l Q hQ (π i) (π j) s f =
      contactDefect M (l ∘ π) Q hQ i j s (reorderTest π f) := by
  have hp (x : Config 2 n) :
      pairCut s (π i) (π j) f x = pairCut s i j (reorderTest π f) (x ∘ π) := by
    simp [pairCut_apply,reorderTest_apply,Function.comp_def]
  rw [contactDefect_apply,contactDefect_apply]
  refine congrArg₂ (· - ·) (h.symmetric n l π _ _ ?_) (h.symmetric n l π _ _ hp)
  intro x
  rw [rotationTestCLM_apply,rotationTestCLM_apply]
  exact hp (fun k => Q.mulVec (x k))

theorem JointConvergence.contact_any (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) (ha : Vanishing a)
    (l : Fin (2+n) → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (hd : Q.det = 1) (ih : ∀ (q : Fin n → Fin N) (g : Test 2 n),
      M n q (rotationTestCLM Q hQ g) = M n q g)
    {i j : Fin (2+n)} (hij : i ≠ j) (f : Test 2 (2+n)) :
    Tendsto (fun s => contactDefect M l Q hQ i j s f) atTop (𝓝 0) := by
  have h01 : Fin.castAdd n (0 : Fin 2) ≠ Fin.castAdd n 1 :=
    (Fin.castAdd_injective 2 n).ne (by decide)
  obtain ⟨π,rfl,rfl⟩ := permute_pair hij h01
  simp_rw [h.contact_reorder l Q hQ π]
  exact h.contact_front hr hs hp he ha _ Q hQ hd ih _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
