module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Shape

/-! # Signed spatial permutations

The same element acts on sites and on real test coordinates.
On each of the two nested subdivisions, a sign change reverses
the order of the corresponding finite interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open StatisticalMechanics Stress.Fixed.Construction.Mesh.Root
open Piece (Position Index Row)

def site : Space →* Equiv.Perm Site := Signed.action Neg.neg neg_neg

def point : Space →* Equiv.Perm Position := Signed.action Neg.neg neg_neg

def index (q : ℕ) : Space →* Equiv.Perm (Index q) := Signed.action Fin.rev Fin.rev_rev

def row (q r : ℕ) : Space →* Equiv.Perm (Row q r) where
  toFun g := Equiv.prodCongr (index q g) (index r g)
  map_one' := by
    rw [map_one,map_one]
    rfl
  map_mul' g h := by
    rw [map_mul,map_mul]
    rfl

theorem site_add (g : Space) (i j : Site) : site g (i+j) = site g i + site g j := by
  funext k
  change (g⁻¹).pull Neg.neg (i+j) k = (g⁻¹).pull Neg.neg i k + (g⁻¹).pull Neg.neg j k
  simp only [Signed.pull,Signed.twist,Pi.add_apply]
  split <;> simp [add_comm]

theorem site_box (g : Space) (n : ℕ) (i : Site) : i ∈ box n ↔ site g i ∈ box n := by
  have h (s : Space) (x : Site) (h : x ∈ box n) : site s x ∈ box n := by
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_
    have hk := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h ((s⁻¹).perm k))
    change -(n : ℤ) ≤ (s⁻¹).pull Neg.neg x k ∧ (s⁻¹).pull Neg.neg x k ≤ (n : ℤ)
    simp only [Signed.pull,Signed.twist]
    split <;> omega
  refine ⟨h g i,fun hi => ?_⟩
  have hu := h g⁻¹ _ hi
  rw [map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply] at hu
  exact hu

theorem embed_site (g : Space) (i : Site) : embed (site g i) = point g (embed i) := by
  funext k
  change (((g⁻¹).pull Neg.neg i k : ℤ) : ℝ) = (g⁻¹).pull Neg.neg (embed i) k
  simp only [Signed.pull,Signed.twist]
  split <;> simp [embed]

private theorem vector_bound (g : Space) (x : Position) : ‖g.vector x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
  simp only [Signed.vector,Signed.pull,Signed.twist]
  split <;> simpa only [norm_neg] using norm_le_pi_norm x (g.perm k)

def point_linear (g : Space) : Position ≃ₗᵢ[ℝ] Position where
  toEquiv := point g
  map_add' x y := by
    change (g⁻¹).vector (x+y) = (g⁻¹).vector x + (g⁻¹).vector y
    funext i
    simp only [Signed.vector_apply,Pi.add_apply,mul_add]
  map_smul' c x := by
    change (g⁻¹).vector (c • x) = c • (g⁻¹).vector x
    funext i
    simp only [Signed.vector_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  norm_map' x := by
    refine le_antisymm (vector_bound g⁻¹ x) ?_
    have h : ‖(point g).symm (point g x)‖ ≤ ‖point g x‖ := vector_bound g _
    rwa [Equiv.symm_apply_apply] at h

theorem point_linear_apply (g : Space) (x : Position) : point_linear g x = point g x := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
