module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Separation

/-! Write the mixed conditional determinant as the difference of
two tests on conditionally independent copies. Only the unperturbed
record mass appears in the denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open WordJet (Direction testNorm)
open WordJet.Shield
open PowerSeries Finset
open scoped Classical

variable {Ω B : Type} [Fintype Ω] [Fintype B]
    (q : Ω → ℝ) (b : Ω → B) (F : Ω → Direction) (m H : Ω → ℝ)

def base (z : B) := ∑ x with b x = z, q x

def row (z : B) := ∑ x with b x = z, C (q x * m x) * F x

def crossedTest (x y : Ω) := C (m x * H y) * (F x * F y)

def straightTest (x y : Ω) := C (m y * H y) * (F x * F y)

def determinant := joint univ q b (crossedTest F m H) - joint univ q b (straightTest F m H)

theorem joint_row : joint univ q b (crossedTest F m H) =
    ∑ z, C (base q b z)⁻¹ * (row q b F m z * row q b F H z) := by
  rw [joint,← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := b) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun z _ => ?_
  rw [row,row,sum_mul,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have he := (mem_filter.mp hx).2
  rw [mul_sum,mul_sum,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  rw [twin,kernel,he,crossedTest]
  split
  · rw [show mass univ q b x = base q b z by rw [mass,he,base]]
    simp only [map_mul]
    ring
  simp

theorem row_formula : determinant q b F m H =
    ∑ z, C (base q b z)⁻¹ *
      (row q b F m z * row q b F H z - row q b F (fun _ => 1) z * row q b F (fun x => m x * H x) z) := by
  have he : straightTest F m H = crossedTest F (fun _ => 1) (fun x => m x * H x) := by
    funext x y
    simp [straightTest,crossedTest]
  simp only [determinant,he,joint_row,mul_sub,sum_sub_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
