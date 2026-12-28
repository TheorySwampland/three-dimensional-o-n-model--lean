module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face.Corridor

/-! Apply the reflected star estimate separately to each face patch.
Subadditivity on the finite graph incurs the number of patches only,
independently of the radius or of the number of sites in a patch. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

open NonGaussian
open Stress.Fixed.Construction.WallGate (ExteriorPin)

variable {K R : ℕ} {C β : ℝ}

private theorem disjoint_image {Λ : Finset Site} {A B : Finset ↥Λ} (hd : Disjoint A B) :
    Disjoint (A.image Subtype.val) (B.image Subtype.val) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hy
  exact Finset.disjoint_left.mp hd hu (Subtype.ext he ▸ hv)

theorem part_upper (hC : 0 ≤ C) (hpin : ExteriorPin C) (hK : 32 ≤ K)
    (hR : 1 ≤ R) (hβ : β ∈ Set.Ioc 0 betaChi) (j : Face.Index K) :
    Patch.τ (Bridge.freeGraph hβ.1.le (box (K*R))) (Face.inner K R) (Face.part K R j) ≤
      C * Real.exp (-((K : ℝ) - 21) * R * m β) := by
  obtain ⟨a,ha⟩ := Face.inner_nonempty K R
  obtain ⟨b,hb⟩ := Face.nonempty hK hR j
  have hd := (Face.disjoint hK hR).mono_right (Face.subset K R j)
  refine patch_le hβ.1.le ha hb hd fun t ht => ?_
  obtain ⟨p,q,hp,hq,h₁,h₂,he,hor⟩ := Face.corridor hK hR j
  have hh := ratio_decay hp hq he hor hβ (Finset.mem_image_of_mem Subtype.val ha)
    (Finset.mem_image_of_mem Subtype.val hb) (disjoint_image hd) ht hC hpin hR
    0 (Face.center K R j) (fun _ hx => Face.inner_radius K R hx)
    (fun _ hx => Face.part_radius K R j hx) h₁ h₂
  rwa [Nat.cast_mul, Nat.cast_sub (by omega : 21 ≤ K), Nat.cast_ofNat, ← neg_mul] at hh

theorem wired_upper (hC : 0 ≤ C) (hpin : ExteriorPin C) (hK : 32 ≤ K)
    (hR : 1 ≤ R) (hβ : β ∈ Set.Ioc 0 betaChi) :
    wired K R β 1 ≤ C * patches K * Real.exp (-((K : ℝ) - 21) * R * m β) := by
  have hk : 4 ≤ K := by omega
  refine (wired_le_homogeneous hk hR hβ.1.le 1).trans ?_
  rw [homogeneous_eq hk hR hβ.1.le]
  refine (Patch.split_one _ _ _ (Face.part K R) (Face.subset K R)
    (fun _ hx => Face.cover hK hR hx)).trans ?_
  refine (Finset.sum_le_sum fun j _ => part_upper hC hpin hK hR hβ j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Face.card]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate
