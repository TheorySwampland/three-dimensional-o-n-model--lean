module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Axis.Line

/-! Integrate the finite product by the same insertion recursion as the
stability test. Integrability is proved simultaneously for every fixed
pair of charged words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision MeasureTheory
open scoped ComplexConjugate

namespace Axis

def slots {A : Source} (ha : Valid A) (k : ℕ) : List (Bool × Label) :=
  List.replicate k (true,⟨A 0,ha 0⟩) ++ List.replicate k (false,⟨A 1,ha 1⟩)

private def test (l : List (Bool × Label)) (t : ℂ) (p n : List Label) (ω : Field 2) :=
  (l.map fun a => 1 + t * (if a.1 then magnetic ω a.2.val else conj (magnetic ω a.2.val))).prod *
    (((p.map Subtype.val).map (magnetic ω)).prod *
      conj ((n.map Subtype.val).map (magnetic ω)).prod)

variable {μ : FieldLaw 2}

private theorem add_step {f g : Field 2 → ℂ} {x y : ℂ} (t : ℂ)
    (hf : Integrable f μ.toMeasure ∧ (∫ ω, f ω ∂μ.toMeasure) = x)
    (hg : Integrable g μ.toMeasure ∧ (∫ ω, g ω ∂μ.toMeasure) = y) :
    Integrable (fun ω => f ω + t * g ω) μ.toMeasure ∧
      (∫ ω, f ω + t * g ω ∂μ.toMeasure) = x + t*y := by
  refine ⟨hf.1.add (hg.1.const_mul t),?_⟩
  rw [integral_add hf.1 (hg.1.const_mul t),integral_const_mul,hf.2,hg.2]

private theorem integral_test (hp : HasProducts μ) (l : List (Bool × Label)) (t : ℂ)
    (p n : List Label) :
    Integrable (test l t p n) μ.toMeasure ∧
      (∫ ω, test l t p n ω ∂μ.toMeasure) = line (table μ) l t p n := by
  induction l generalizing p n with
  | nil =>
    unfold test
    simp only [List.map_nil,List.prod_nil,one_mul]
    exact ⟨integrable_word hp _ _,rfl⟩
  | cons a l ih =>
    rcases a with ⟨s,x⟩
    cases s
    · have he : test ((false,x)::l) t p n =
          fun ω => test l t p n ω + t * test l t p (x::n) ω := by
        funext ω
        simp only [test,List.map_cons,List.prod_cons,Bool.false_eq_true,↓reduceIte,map_mul]
        ring
      rw [he]
      exact add_step t (ih p n) (ih p (x::n))
    · have he : test ((true,x)::l) t p n =
          fun ω => test l t p n ω + t * test l t (x::p) n ω := by
        funext ω
        simp only [test,List.map_cons,List.prod_cons,↓reduceIte]
        ring
      rw [he]
      exact add_step t (ih p n) (ih (x::p) n)

theorem finite_line {A : Source} (hp : HasProducts μ) (ha : Valid A) (k : ℕ) (t : ℂ) :
    finite μ A k t = line (table μ) (slots ha k) (t / k) [] [] := by
  refine (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)).trans
    (integral_test hp (slots ha k) (t / k) [] []).2
  simp [slots,test]

end Axis
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
end
