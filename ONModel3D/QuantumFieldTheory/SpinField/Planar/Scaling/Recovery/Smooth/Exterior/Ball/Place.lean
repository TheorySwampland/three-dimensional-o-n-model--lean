module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Test

/-!
# Translating, turning and scaling two magnetic regions

Use the inverse similarity on the tests of the placed regions.
The two centered moments and their covariance are carried by one
joint law, so the coefficient is independent of the placement.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open Critical Stress MeasureTheory QFTInfra.Foundation
open Scaling.Transformation.Similarity (test test_apply eq_test)

variable {μ : FieldLaw 2} {U V : Set (Point 2)} {C Δ k : ℝ}
    {Q : Matrix (Fin 3) (Fin 3) ℝ}

def place (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Point 2) (k : ℝ) (x : Point 2) :=
  k • Q.mulVec x + b

theorem Separated.place_image (h : Separated μ U V C) (hc : ConformalLaw μ Δ)
    (hQ : Q.transpose * Q = 1) (b : Point 2) (hk : 0 < k) :
    Separated μ (place Q b k '' U) (place Q b k '' V) C := by
  let A := place Q b k '' U
  let B := place Q b k '' V
  let s : Spacing := ⟨k⁻¹,inv_pos.mpr hk⟩
  let c := -(k⁻¹ • Q.transpose.mulVec b)
  have hQ' : Q.transpose.transpose * Q.transpose = 1 := by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hQ
  let T := test Q.transpose hQ' c s Δ
  have he (x : Point 2) : s.val • Q.transpose.mulVec (place Q b k x) + c = x := by
    simp only [s,c,place,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
      hQ,Matrix.one_mulVec,smul_add,inv_smul_smul₀ hk.ne',add_neg_cancel_right]
  have hj : Function.Injective (place Q b k) := Function.LeftInverse.injective
    (g := fun y => s.val • Q.transpose.mulVec y + c) he
  have hu {D : Set (Point 2)} (f : Compact (place Q b k '' D)) (x : Point 2)
      (hx : x ∉ D) : T f.val x = 0 := by
    have hf : place Q b k x ∉ place Q b k '' D := by
      rintro ⟨y,hy,eq⟩
      exact hx (hj eq ▸ hy)
    have hw := test_apply Q.transpose hQ' c s Δ f.val (place Q b k x)
    rw [he,f.property.2 _ hf,smul_zero] at hw
    exact hw
  let f := source A B
  have hf (i) : HasCompactSupport ⇑(f i) := by
    cases i with
    | inl a => exact a.property.1
    | inr a => exact a.property.1
  refine h.transport (fun i => T (f i)) (fun i => hu i) (fun i => hu i) (same_record ?_)
  intro n d
  obtain ⟨g,hg,hg'⟩ := (hc n (f ∘ d) (fun i => hf (d i))).1 Q.transpose c s.val hQ' s.property
  have htg : g = (fun i => T (f i)) ∘ d := funext fun i =>
    eq_test Q.transpose hQ' c s (hg' i)
  exact htg ▸ hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
