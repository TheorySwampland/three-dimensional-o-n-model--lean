module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Series

/-! Encode a single direction by a formal ray. Its Cauchy products
use exactly the ordinary natural number antidiagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior

open Finset Reference.Action Reference.Action.Series
open scoped Classical

variable {E : Type*} [AddCommGroup E]

def ray (x : E) : Series Unit E :=
  ofFn fun d => if d = Finsupp.single () 1 then x else 0

theorem ray_zero (x : E) : term 0 (ray x) = 0 := by
  rw [ray,term_ofFn,ite_eq_right (by intro he; simpa using congrArg (fun d : Unit →₀ ℕ => d ()) he)]

theorem ray_term (x : E) (n : ℕ) :
    term (Finsupp.single () n) (ray x) = if n = 1 then x else 0 := by
  simp [ray]

theorem single_apply (d : Unit →₀ ℕ) : Finsupp.single () (d ()) = d := by
  apply Finsupp.ext
  intro i
  cases i
  simp

theorem diagonal (n : ℕ) (f : ((Unit →₀ ℕ) × (Unit →₀ ℕ)) → E) :
    ∑ a ∈ antidiagonal (Finsupp.single () n), f a =
    ∑ a ∈ antidiagonal n, f (Finsupp.single () a.1,Finsupp.single () a.2) := by
  refine sum_bij (fun a _ => (a.1 (),a.2 ())) ?_ ?_ ?_ ?_
  · intro a ha
    simpa only [HasAntidiagonal.mem_antidiagonal,Finsupp.add_apply,Finsupp.single_eq_same] using
      congrArg (fun d : Unit →₀ ℕ => d ()) (HasAntidiagonal.mem_antidiagonal.mp ha)
  · intro a _ b _ h
    have hf : a.1 () = b.1 () := congrArg Prod.fst h
    have hs : a.2 () = b.2 () := congrArg Prod.snd h
    exact Prod.ext (by simpa only [single_apply] using congrArg (Finsupp.single ()) hf)
      (by simpa only [single_apply] using congrArg (Finsupp.single ()) hs)
  · intro a ha
    refine ⟨(Finsupp.single () a.1,Finsupp.single () a.2),?_,by simp⟩
    rw [HasAntidiagonal.mem_antidiagonal,← Finsupp.single_add,HasAntidiagonal.mem_antidiagonal.mp ha]
  · intro a _
    simp only [single_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior
end
