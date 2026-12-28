module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Identity

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Radial

/-! The six-direction magnetic packet in the punctured ball. Its pairing
with every exterior magnetic word is the prescribed point splitting. -/

abbrev Index := Fin 3 × Bool × Fin 2

def dir (i : Index) : Point 2 := faceDirection i.1 i.2.1
def color (i : Index) : Fin 2 := i.2.2

def amplitude (Δ B h : ℝ) : ℝ :=
  (-(3 * Δ) / (8 * Real.pi * B)) * ((2 * h) ^ (2 * Δ - 3) / 2)

def coefficient (Δ B h : ℝ) (A : Tensor) (i : Index) : ℝ :=
  amplitude Δ B h * weight A i.1 i.2.1

theorem dir_ne (i : Index) : dir i ≠ 0 := faceDirection_ne_zero _ _
theorem radius_dir (i : Index) : radius (dir i) = 1 := faceDirection_unit _ _

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B h t : ℝ}

theorem radius_face (hh : 0 < h) (i : Index) : radius (h • dir i) = h := by
  rw [radius_smul hh.le, radius_dir, mul_one]

def face (hh : 0 < h) (h1 : h < 1) (i : Index) : Word where
  length := 2
  label := ![color i, color i]
  point := ![h • dir i, -(h • dir i)]
  distinct := injective_two (fun he => smul_ne_zero hh.ne' (dir_ne i) (neg_eq_self.mp he.symm))
  nonzero j := by
    fin_cases j <;> simp [smul_ne_zero hh.ne' (dir_ne i)]
  inside j := by
    fin_cases j <;> simpa [radius_neg, radius_face hh] using h1

theorem face_scale (hh : 0 < h) (h1 : h < 1) (i : Index) (Δ : ℝ) :
    (face hh h1 i).scale Δ = h ^ (2 * Δ) * h ^ (2 * Δ) := by
  change (∏ j : Fin 2, radius (![h • dir i, -(h • dir i)] j) ^ (2 * Δ)) = _
  simp [Fin.prod_univ_two, radius_neg, radius_face hh]

theorem face_outer (hh : 0 < h) (h1 : h < 1) (i : Index) :
    (face hh h1 i).outer = ![h⁻¹ • dir i, -(h⁻¹ • dir i)] := by
  change inversion ∘ ![h • dir i, -(h • dir i)] = _
  have he : (h ^ 2)⁻¹ * h = h⁻¹ := by field_simp
  funext j
  fin_cases j <;> simp [inversion, radius_neg, radius_face hh, smul_neg, smul_smul, he]

theorem face_pairing (hc : G.IsConformal (fun _ => Δ)) (hh : 0 < h) (h1 : h < 1)
    (i : Index) (b : Word) :
    pairing G Δ (face hh h1 i) b = (b.scale Δ)⁻¹ *
      G (b.length + 2) (Fin.cons (.inl (color i)) (Fin.cons (.inl (color i)) (.inl ∘ b.label)))
        (Fin.cons (h • dir i) (Fin.cons (-(h • dir i)) b.outer)) := by
  have ha : Function.Injective (Fin.append (face hh h1 i).point b.outer) :=
    Fin.append_injective_iff.mpr ⟨(face hh h1 i).distinct, b.outer_distinct,
      fun k j he => (((face hh h1 i).inside k).trans (b.outside j)).ne (congrArg radius he)⟩
  rw [pairing_right hc]
  exact congrArg ((b.scale Δ)⁻¹ * ·) (spin_append_two hc _ _ _ _ _ _ ha)

theorem response_face (hc : G.IsConformal (fun _ => Δ)) (hh : 0 < h) (h1 : h < 1)
    (A : Tensor) (B : ℝ) (b : Word) :
    response G Δ (face hh h1) (coefficient Δ B h A) b =
      (b.scale Δ)⁻¹ * splitStress G Δ B h A 0 (.inl ∘ b.label) b.outer := by
  simp only [response, Fintype.sum_prod_type, face_pairing hc, coefficient, amplitude,
    color, dir, splitStress, zero_add, zero_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
