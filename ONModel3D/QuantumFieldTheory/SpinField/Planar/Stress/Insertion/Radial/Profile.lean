module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Scale

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Radial

/-! As in the shear calibration, a dilation by the second width converts
a reflected four-point measurement into a split response to a fixed pair.
For arbitrary polarizations and widths the new width is their product. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B h t : ℝ}

def profile (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (A D : Tensor) (u : ℝ) : ℝ :=
  ∑ i, coefficient Δ B 1 D i *
    splitStress G Δ B u A 0 (.inl ∘ ![color i, color i]) ![dir i, -dir i]

def profileLimit (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (A D : Tensor) : ℝ :=
  ∑ i, coefficient Δ B 1 D i *
    G 3 (Fin.cons (.inr A) (.inl ∘ ![color i, color i]))
      (Fin.cons 0 ![dir i, -dir i])

theorem profile_tendsto (hs : HasPointSplitting G Δ B) {A : Tensor} (ha : A.IsSymm)
    (D : Tensor) :
    Tendsto (profile G Δ B A D) (𝓝[>] 0) (𝓝 (profileLimit G Δ B A D)) := by
  unfold profile profileLimit
  refine tendsto_finsetSum _ fun i _ => ?_
  have hz := dir_ne i
  have hn : dir i ≠ -dir i := fun he => hz (neg_eq_self.mp he.symm)
  have hi : Function.Injective (Fin.cons (0 : Point 2) ![dir i, -dir i]) :=
    injective_three hz.symm (neg_ne_zero.mpr hz).symm hn
  exact (hs 2 _ _ _ hi _ ha).const_mul _

private theorem weighted_scale (ht : 0 < t) (h1 : t < 1)
    (Δ B : ℝ) (D : Tensor) (i : Index) :
    coefficient Δ B t D i * ((face ht h1 i).scale Δ)⁻¹ =
      coefficient Δ B 1 D i * t ^ (-((2 : ℕ) : ℝ) * Δ - 3) := by
  have ha := amplitude_mul Δ B ht one_pos
  rw [mul_one] at ha
  have he : t ^ (2 * Δ - 3) * (t ^ (2 * Δ) * t ^ (2 * Δ))⁻¹ =
      t ^ (-((2 : ℕ) : ℝ) * Δ - 3) := by
    rw [← Real.rpow_add ht, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    congr 1
    norm_num
    ring
  rw [coefficient, coefficient, ha, face_scale, ← he]
  ring

theorem weighted_response (hc : G.IsConformal (fun _ => Δ))
    (hh : 0 < h) (hh' : h < 1) (ht : 0 < t) (ht' : t < 1)
    (A D : Tensor) (B : ℝ) (i : Index) :
    coefficient Δ B t D i * response G Δ (face hh hh') (coefficient Δ B h A) (face ht ht' i) =
      coefficient Δ B 1 D i *
        splitStress G Δ B (t * h) A 0 (.inl ∘ ![color i, color i]) ![dir i, -dir i] := by
  let a := face ht ht' i
  have he : (fun j => t • a.outer j + 0) = ![dir i, -dir i] := by
    change (fun j : Fin 2 => t • (face ht ht' i).outer j + 0) = _
    rw [face_outer]
    funext j
    fin_cases j <;> simp [smul_neg, smul_inv_smul₀ ht.ne']
  have hm := move_split hc ht hh A B a.label a.outer_distinct
    (fun j => hh'.trans (a.outside j)) 0
  rw [he] at hm
  rw [response_face hc, ← mul_assoc, weighted_scale ht ht', mul_assoc]
  exact congrArg (coefficient Δ B 1 D i * ·) hm.symm

theorem product_face (hc : G.IsConformal (fun _ => Δ))
    (hh : 0 < h) (hh' : h < 1) (ht : 0 < t) (ht' : t < 1)
    (A D : Tensor) (B : ℝ) :
    product G Δ (face hh hh') (coefficient Δ B h A)
      (face ht ht') (coefficient Δ B t D) = profile G Δ B A D (t * h) := by
  rw [product, Finset.sum_comm, profile]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← weighted_response hc hh hh' ht ht' A D B i, response, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
