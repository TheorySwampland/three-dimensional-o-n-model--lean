module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.RemoveContact
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Separated rotations determine the full joint rotation identity at
every order. The induction step lowers the word length by two in each
pair limit, without an assumption on diagonal mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationTestCLM rotationTestCLM_apply)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}

def SeparatedRotations (M : MomentFamily N) : Prop :=
  ∀ n (l : Fin n → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1),
    Q.det = 1 → ∀ f : Test 2 n, HasCompactSupport ⇑f →
    Disjoint (tsupport ⇑f) (coincidenceLocus 2 n) → M n l (rotationTestCLM Q hQ f) = M n l f

theorem JointConvergence.rotation_of_separated (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) (ha : Vanishing a)
    (hsep : SeparatedRotations M) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (hd : Q.det = 1) (n : ℕ) (l : Fin n → Fin N) (f : Test 2 n) :
    M n l (rotationTestCLM Q hQ f) = M n l f := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine SchwartzMap.dense_hasCompactSupport.induction
      (P := fun g : Test 2 n => M n l (rotationTestCLM Q hQ g) = M n l g) ?_
      (isClosed_eq ((M n l).continuous.comp (rotationTestCLM Q hQ).continuous)
        (M n l).continuous) f
    intro g hg
    refine rotation_of_contact_limit M l Q hQ (hsep n l Q hQ hd) ?_ g hg
    intro i j hij t
    have hn : 2 ≤ n := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact h.contact_any hr hs hp he ha l Q hQ hd (ih k (by omega)) hij t

theorem JointConvergence.proper_rotation (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) (ha : Vanishing a)
    (hsep : SeparatedRotations M)
    (n : ℕ) (l : Fin n → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (hd : Q.det = 1) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun i => Q.mulVec (x i))) :
    M n l g = M n l f := by
  have hg : g = rotationTestCLM Q hQ f := SchwartzMap.ext hfg
  rw [hg,h.rotation_of_separated hr hs hp he ha hsep Q hQ hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
