module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Mirror

/-!
# Cutting a word at the midpoint of a transfer

The two half transfers coincide. Taking the adjoint reverses the
transverse displacement but leaves the time displacement unchanged.
The squared norms on either side are therefore ordinary moments of
the corresponding reflected words.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Grid (Law)
open Shear (projection Gap Regular gamma)
open Real (exp)
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

variable {ν : Law} {R A B N γ η b : ℝ} {t j k : Fin 3} {n : ℕ}

namespace Frame

variable (P : Frame ν R A t j)

/-- Transfer between the unperturbed sites at imaginary height b. -/
def forward (b : ℝ) (a c : Letter) := P.link (b * Complex.I) (embed a.2) (embed c.2)

def half (b : ℝ) (a c : Letter) :=
  P.D.transfer P.π (b * Complex.I) (((c.2 t - a.2 t : ℝ) : ℂ) / 2)
    (((c.2 j - a.2 j : ℝ) : ℂ) / 2)
    (((c.2 P.third - a.2 P.third : ℝ) : ℂ) / 2)

def center (t : Fin 3) (a c : Letter) := (a.2 t + c.2 t) / 2

theorem half_sq (b : ℝ) (a c : Letter) :
    P.half b a c * P.half b a c = P.forward b a c := by
  simp only [half, Cone.Modes.transfer_square, forward, link, embed, Complex.ofReal_sub]

theorem half_star (b : ℝ) (a c : Letter) :
    star (P.half b a c) =
      P.D.transfer P.π (b * Complex.I) (((c.2 t - a.2 t : ℝ) : ℂ) / 2)
        (-(((c.2 j - a.2 j : ℝ) : ℂ) / 2))
        (-(((c.2 P.third - a.2 P.third : ℝ) : ℂ) / 2)) := by
  simp only [half, Cone.Modes.transfer_star, map_div₀, map_ofNat, map_mul,
    Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_neg]

theorem product_append (b : ℝ) (p q : List Letter) (a c : Letter) :
    P.product b (p ++ a :: c :: q) =
      P.product b (p ++ [a]) * (P.forward b a c * P.product b (c :: q)) :=
  chain_join _ _ _ _ _ _

theorem product_reflected (z b : ℝ) (p : List Letter) :
    P.product b (reflected t z p) = star (P.product b p) := by
  refine chain_star (P.insert ∘ Prod.fst) (P.forward b) (reflect t z)
    (fun a => (P.insert_self a.1).symm) (fun a c => ?_) p
  simp only [forward, link, embed, reflect_first, reflect_second P.axis, reflect_second P.first,
    Cone.Modes.transfer_star, map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal, mul_neg,
    neg_neg, Complex.ofReal_sub]
  congr 1 <;> ring

private theorem bridge_left (b : ℝ) (a c : Letter) :
    P.forward b a (reflect t (center t a c) a) = P.half b a c * star (P.half b a c) := by
  rw [P.half_star, half, ← P.D.transfer_add]
  simp only [forward, link, embed, reflect_first, reflect_second P.axis, reflect_second P.first,
    center, Complex.ofReal_sub]
  push_cast
  congr 1 <;> ring

private theorem bridge_right (b : ℝ) (a c : Letter) :
    P.forward b (reflect t (center t a c) c) c = star (P.half b a c) * P.half b a c := by
  rw [P.half_star, half, ← P.D.transfer_add]
  simp only [forward, link, embed, reflect_first, reflect_second P.axis, reflect_second P.first,
    center, Complex.ofReal_sub]
  push_cast
  congr 1 <;> ring

def left (b : ℝ) (p : List Letter) (a c : Letter) :=
  P.product b (p ++ [a]) * P.half b a c

def right (b : ℝ) (q : List Letter) (a c : Letter) :=
  P.half b a c * P.product b (c :: q)

theorem product_cut (b : ℝ) (p q : List Letter) (a c : Letter) :
    P.product b (p ++ a :: c :: q) = P.left b p a c * P.right b q a c := by
  rw [product_append, ← half_sq, left, right]
  simp only [mul_assoc]

theorem left_product (b : ℝ) (p : List Letter) (a c : Letter) :
    P.product b ((p ++ [a]) ++ reflected t (center t a c) (p ++ [a])) =
      P.left b p a c * star (P.left b p a c) := by
  let z := center t a c
  have he : reflected t z (p ++ [a]) = reflect t z a :: reflected t z p := by
    simp [reflected]
  rw [he, List.append_assoc, List.cons_append, List.nil_append, product_append,
    ← he, product_reflected, P.bridge_left, left, star_mul]
  simp only [mul_assoc]

theorem right_product (b : ℝ) (q : List Letter) (a c : Letter) :
    P.product b (reflected t (center t a c) (c :: q) ++ (c :: q)) =
      star (P.right b q a c) * P.right b q a c := by
  let z := center t a c
  have he : reflected t z (c :: q) = reflected t z q ++ [reflect t z c] := by
    simp [reflected]
  rw [he, List.append_assoc, List.cons_append, List.nil_append, product_append, ← he,
    product_reflected, P.bridge_right, right, star_mul]
  simp only [mul_assoc]

theorem right_norm_sq (b : ℝ) (q : List Letter) (a c : Letter) :
    ‖P.right b q a c P.L.vac‖^2 =
      ‖P.reading b (reflected t (center t a c) (c :: q) ++ (c :: q))‖ := by
  rw [reading, P.right_product, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp

theorem left_norm_sq (b : ℝ) (p : List Letter) (a c : Letter) :
    ‖(star (P.left b p a c)) P.L.vac‖^2 =
      ‖P.reading b ((p ++ [a]) ++ reflected t (center t a c) (p ++ [a]))‖ := by
  rw [reading, P.left_product, mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    inner_self_eq_norm_sq_to_K]
  simp

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
