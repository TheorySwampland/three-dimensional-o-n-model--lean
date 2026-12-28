module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Profile

/-! A signed difference of orthogonal diameters has the same squared
norm as the given magnetic shear. The argument transports both pairs
by a common orthogonal matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Geometry Insertion.Radial Matrix
open scoped Topology

namespace Shear

abbrev Direction := {v : Point 2 // radius v = 1}

variable {G : ScalarStressKernel 2 (Fin 2)} {P : Four} {Δ h : ℝ}

def diameter (hh : 0 < h) (h1 : h < 1) (u : Direction) (i : Fin 2) : Word where
  length := 2
  label := ![i, i]
  point := ![h • u.val, -(h • u.val)]
  distinct := by
    have hu : u.val ≠ 0 := fun he =>
      one_ne_zero (u.property.symm.trans (by simp [he, radius]))
    exact injective_two (fun e => smul_ne_zero hh.ne' hu (neg_eq_self.mp e.symm))
  nonzero j := by
    have hu : u.val ≠ 0 := fun he =>
      one_ne_zero (u.property.symm.trans (by simp [he, radius]))
    fin_cases j <;> simp [smul_ne_zero hh.ne' hu]
  inside j := by
    fin_cases j <;> simpa [radius_neg, radius_smul hh.le, u.property] using h1

theorem diameter_scale (hh : 0 < h) (h1 : h < 1) (u : Direction) (i : Fin 2) (Δ : ℝ) :
    (diameter hh h1 u i).scale Δ = h ^ (2 * Δ) * h ^ (2 * Δ) := by
  change (∏ j : Fin 2, radius (![h • u.val, -(h • u.val)] j) ^ (2 * Δ)) = _
  simp [Fin.prod_univ_two, radius_neg, radius_smul hh.le, u.property]

theorem diameter_outer (hh : 0 < h) (h1 : h < 1) (u : Direction) (i : Fin 2) :
    (diameter hh h1 u i).outer = ![h⁻¹ • u.val, -(h⁻¹ • u.val)] := by
  change inversion ∘ ![h • u.val, -(h • u.val)] = _
  have he : (h ^ 2)⁻¹ * h = h⁻¹ := by field_simp
  funext j
  fin_cases j <;>
    simp [inversion, radius_neg, radius_smul hh.le, u.property, smul_neg, smul_smul, he]

def tilted (s : Bool) : Direction := ⟨unitDiagonal s, unit_radius s⟩

theorem diameter_tilted (hh : 0 < h) (h1 : h < 1) (s : Bool) (i : Fin 2) :
    diameter hh h1 (tilted s) i = packet hh h1 (s, i) := by
  unfold diameter tilted packet face
  simp only [dir, faceDirection_two, color]

def reference : Direction := ⟨axisTime, radius_axisTime⟩
def faceVector (k : Fin 3) (s : Bool) : Direction := ⟨faceDirection k s, faceDirection_unit k s⟩

theorem diameter_face (hh : 0 < h) (h1 : h < 1) (k : Fin 3) (s : Bool) (i : Fin 2) :
    diameter hh h1 (faceVector k s) i = face hh h1 (k, s, i) := rfl

private theorem magnet_diameter (hh : 0 < h) (h1 : h < 1) (u v : Direction) (i j : Fin 2) (Δ : ℝ) :
    pairing G Δ (diameter hh h1 u i) (diameter hh h1 v j) =
      (h ^ (2 * Δ) * h ^ (2 * Δ))⁻¹ *
      spin G 4 ![i, i, j, j] ![h⁻¹ • u.val, -(h⁻¹ • u.val), h • v.val, -(h • v.val)] := by
  have ha {α : Type} (a b c d : α) : Fin.append ![a, b] ![c, d] = ![a, b, c, d] := by
    funext k
    fin_cases k <;> rfl
  rw [pairing, diameter_outer, diameter_scale]
  change _ * spin G 4 (Fin.append ![i, i] ![j, j])
    (Fin.append ![h⁻¹ • u.val, -(h⁻¹ • u.val)] ![h • v.val, -(h • v.val)]) = _
  rw [ha, ha]

private theorem pairing_rotate (hc : G.IsConformal (fun _ => Δ))
    (hh : 0 < h) (h1 : h < 1) {Q : Tensor} (hQ : Q.transpose * Q = 1)
    {u v : Direction} {s t : Bool} (hu : Q.mulVec (unitDiagonal s) = u.val)
    (hv : Q.mulVec (unitDiagonal t) = v.val) (i j : Fin 2) :
    pairing G Δ (diameter hh h1 u i) (diameter hh h1 v j) =
      pairing G Δ (packet hh h1 (s, i)) (packet hh h1 (t, j)) := by
  have hi := inv_pos.mpr hh
  have hx := smul_ne_zero hi.ne' (unit_ne_zero s)
  have hy := smul_ne_zero hh.ne' (unit_ne_zero t)
  have ha := distinct hx hy (by
    rw [radius_pair hi, radius_pair hh]
    exact (h1.trans ((one_lt_inv₀ hh).mpr h1)).ne')
  have hw := (conformal_spin hc 4 ![i, i, j, j] _ ha).1 Q 0 1 hQ one_pos
  rw [← diameter_tilted, ← diameter_tilted, magnet_diameter, magnet_diameter]
  have he : (fun k => (1 : ℝ) • Q.mulVec (![h⁻¹ • unitDiagonal s, -(h⁻¹ • unitDiagonal s),
      h • unitDiagonal t, -(h • unitDiagonal t)] k) + 0) =
      ![h⁻¹ • u.val, -(h⁻¹ • u.val), h • v.val, -(h • v.val)] := by
    funext k
    fin_cases k <;> simp [mulVec_smul, mulVec_neg, hu, hv]
  rw [he, Real.one_rpow, one_mul] at hw
  exact congrArg (_ * ·) hw

/-- An ordered orthonormal frame selects a signed packet. -/
def oriented (hh : 0 < h) (h1 : h < 1) (u v : Direction) (i : Bool × Fin 2) : Word :=
  diameter hh h1 (if i.1 then u else v) i.2

theorem orthogonal_square (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hh : 0 < h) (h1 : h < 1) (u v : Direction) (huv : u.val ⬝ᵥ v.val = 0) :
    product G Δ (oriented hh h1 u v) (packetWeight Δ h) (oriented hh h1 u v) (packetWeight Δ h) =
      2 * shearSquare P Δ h := by
  obtain ⟨Q, hQ, he, hf⟩ := map_diagonals u.property v.property huv
  have heq (s : Bool) : Q.mulVec (unitDiagonal s) = (if s then u else v).val := by
    cases s
    · exact hf
    · exact he
  rw [← packet_square hm hh h1 Δ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (_ * ·) (pairing_rotate hc hh h1 hQ (heq i.1) (heq j.1) i.2 j.2)

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
