module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.TwoPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Inward readings of axial cubic insertions in the same
observation sphere have an explicit positive Gram kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Stress
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedLaw)
open Recovery.Strong.Magnetic (info_mono)
open Stress.Insertion.Radial (Lowest)
open Annulus.Symmetry (fixedEigen)
open Stress.Geometry (radius_neg radius_smul)
open Current.Lattice.Unique (radius_triangle)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {x e : Point 2} {R t u : Spacing}

def halfHeight (t : Spacing) : Spacing := ⟨t.val/2,half_pos t.property⟩

private theorem ray_chamber (he : radius e = 1) (hR : t.val + (halfHeight t).val ≤ R.val) :
    chamber (t.val • e + x) (halfHeight t) ⊆ chamber x R := by
  intro y hy
  have ht := radius_triangle y x (t.val • e + x)
  rw [add_sub_cancel_right,radius_smul t.property.le,he,mul_one,
    ← neg_sub y (t.val • e+x),radius_neg] at ht
  have hy' : radius (y - (t.val • e+x)) < (halfHeight t).val := hy
  change radius (y-x) < R.val
  linarith only [ht,hy',hR]

theorem ray_insertion_inside (z : space Q Δ) (he : radius e = 1)
    (hR : t.val + (halfHeight t).val ≤ R.val) :
    insertion s h z (t.val • e + x) (halfHeight t) ∈ Radial.interior Q x R := by
  apply (chamber_mem s x R _).mpr
  exact ((chamber_mem s _ _ _).mp (insertion_inside s h z _ _)).mono
    (info_mono (ray_chamber he hR))

def rayObservation (z : space Q Δ) (x e : Point 2) (R t : Spacing)
    (he : radius e = 1) (ht : t.val < R.val/4) : Radial.interior Q x R :=
  ⟨insertion s h z (t.val • e + x) (halfHeight t),ray_insertion_inside s h z he
    (by
      have hR : 0 < R.val := R.property
      change t.val + t.val/2 ≤ R.val
      linarith only [ht,hR])⟩

def rayState (z : space Q Δ) (x e : Point 2) (R t : Spacing)
    (he : radius e = 1) (ht : t.val < R.val/4) : space Q Δ :=
  Radial.inward s x R (rayObservation s h z x e R t he ht)

private theorem inversion_ray (he : radius e = 1) (ht : 0 < (t.val : ℝ)) :
    inversion (t.val⁻¹ • e) = t.val • e := by
  rw [inversion,radius_smul (inv_nonneg.mpr ht.le),he,mul_one,smul_smul]
  congr 1
  field_simp [ht.ne']

private theorem unit_state_pair (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z)
    (he : radius e = 1) (ht : t.val < unit.val/4) (hu : u.val < unit.val/4) :
    ⟪rayState s h z 0 e unit t he ht,rayState s h z 0 e unit u he hu⟫ =
      ((1-t.val*u.val)^6)⁻¹ * ‖z‖^2 := by
  let q : Point 2 := t.val⁻¹ • e
  have hq : radius q = t.val⁻¹ := by
    rw [show q = t.val⁻¹ • e from rfl,radius_smul (inv_nonneg.mpr t.property.le),he,mul_one]
  have hv : inversion q = t.val • e := inversion_ray he t.property
  have hqt : 4 < radius q := by
    rw [hq,← one_div,lt_div_iff₀ t.property]
    change t.val < 1/4 at ht
    linarith only [ht]
  have h₁ : (halfHeight t).val + radius (inversion q) ≤ 2 := by
    rw [hv,radius_smul t.property.le,he,mul_one]
    change t.val/2 + t.val ≤ 2
    change t.val < 1/4 at ht
    linarith only [ht]
  have h₂ : u.val + (halfHeight u).val ≤ halfUnit.val := by
    change u.val + u.val/2 ≤ 1/2
    change u.val < 1/4 at hu
    linarith only [hu]
  let F := (⟨insertion s h z (u.val • e + 0) (halfHeight u),
    ray_insertion_inside s h z he h₂⟩ : Radial.interior Q 0 halfUnit)
  have ha : (rayObservation s h z 0 e unit t he ht).val =
      insertion s h z (inversion q) (halfHeight t) := by
    change insertion s h z (t.val • e + 0) (halfHeight t) = _
    rw [hv,add_zero]
  have hpair := double_pair s h ho hz hl (by linarith only [hqt]) h₁
    (rayObservation s h z 0 e unit t he ht) ha F
  change ⟪rayState s h z 0 e unit t he ht,rayState s h z 0 e unit u he hu⟫ =
    radius q ^ 6 * ⟪insertion s h z q unit,F.val⟫ at hpair
  rw [hpair,hq]
  have hδ : 0 < t.val⁻¹ - u.val := by
    rw [hq] at hqt
    change u.val < 1/4 at hu
    linarith only [hqt,hu]
  have hsep : unit.val + (halfHeight u).val ≤ t.val⁻¹ - u.val := by
    rw [hq] at hqt
    change u.val < 1/4 at hu
    change 1 + u.val/2 ≤ t.val⁻¹ - u.val
    linarith only [hqt,hu]
  change _ * ⟪insertion s h z q unit,insertion s h z (u.val • e + 0) (halfHeight u)⟫ = _
  rw [add_zero,pair_offset,show q - u.val • e = (t.val⁻¹-u.val) • e by rw [sub_smul],
    ray_pair s h ho hz hl he hδ hsep]
  have htu : t.val*u.val < 1 := by
    change t.val < 1/4 at ht
    change u.val < 1/4 at hu
    calc
      t.val*u.val ≤ (1/4:ℝ)*(1/4) := mul_le_mul ht.le hu.le u.property.le (by norm_num)
      _ < 1 := by norm_num
  field_simp [t.property.ne',hδ.ne',(sub_pos.mpr htu).ne']

private def relativeHeight (R t : Spacing) : Spacing := ⟨t.val/R.val,div_pos t.property R.property⟩

private theorem relative_lt (ht : t.val < R.val/4) :
    (relativeHeight R t).val < unit.val/4 :=
  (div_lt_iff₀ R.property).mpr (by simpa [unit,div_eq_inv_mul] using ht)

private theorem rayState_scale (he : radius e = 1) (ht : t.val < R.val/4) :
    rayState s h z x e R t he ht =
      (R.val^3)⁻¹ • rayState s h z 0 e unit (relativeHeight R t) he (relative_lt ht) := by
  let U := rayObservation s h z 0 e unit (relativeHeight R t) he (relative_lt ht)
  let V := rayObservation s h z x e R t he ht
  have hpos := pow_ne_zero 3 R.property.ne'
  have heq : place s x R U.val = R.val^3 • V.val := by
    change place s x R (insertion s h z ((t.val/R.val) • e + 0)
      (halfHeight (relativeHeight R t))) = R.val^3 • insertion s h z (t.val • e+x) (halfHeight t)
    rw [add_zero,place_shift,scale_insertion,map_smul,shift_insertion,smul_smul,mul_div_cancel₀ _ R.property.ne']
    congr 2
    apply Subtype.ext
    change R.val * (t.val/R.val/2) = t.val/2
    field_simp [R.property.ne']
  have hc : (⟨_,chamber_place s x R U.property⟩ : Radial.interior Q x R) = R.val^3 • V :=
    Subtype.ext heq
  have hm := inward_place s x R U
  rw [hc,map_smul] at hm
  change Radial.inward s x R V = (R.val^3)⁻¹ • Radial.inward s 0 unit U
  rw [← hm,smul_smul,inv_mul_cancel₀ hpos,one_smul]

/-- The common-sphere kernel at radius `R` for small positive
heights on the same unit ray. The center and radius belong to the
same ambient field for every pair of heights. -/
theorem ray_kernel (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z)
    (he : radius e = 1) (ht : t.val < R.val/4) (hu : u.val < R.val/4) :
    ⟪rayState s h z x e R t he ht,rayState s h z x e R u he hu⟫ =
      (R.val^6)⁻¹ * ‖z‖^2 * ((1-t.val*u.val/R.val^2)^6)⁻¹ := by
  rw [rayState_scale s h he ht,rayState_scale s h he hu,real_inner_smul_left,
    real_inner_smul_right,unit_state_pair s h ho hz hl he]
  have heq : (relativeHeight R t).val * (relativeHeight R u).val = t.val*u.val/R.val^2 := by
    change t.val/R.val * (u.val/R.val) = _
    rw [div_mul_div_comm,pow_two]
  rw [heq,← mul_assoc,← mul_inv,← pow_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
