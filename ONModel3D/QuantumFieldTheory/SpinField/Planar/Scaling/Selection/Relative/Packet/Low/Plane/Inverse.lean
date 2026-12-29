module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Emission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Covariant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local
import Mathlib.Tactic.Linarith

/-! Pair a primary insertion read inward on the unit sphere with a
smaller ball by inverting its center. Punctured compact words give
the identity and their density extends it to the whole ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Stress Matrix
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Plane (chamber remote)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Stress.Multiple.Expansion.Window (Block placeTest_compact placeTest_support kelvin_acts)
open Stress.Shear.Net.Window (Atom raw reflected placed_total unitTest unit_apply)
open Current.Lattice.Unique (Within radius_triangle regionSpace_ball raw_mem)
open Stress.Insertion.Radial (Eigen Lowest spatial)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Recovery.Layer.Match.Sphere (rev)
open Equator.Rigid.Special.Interior (twist_interior)
open Stress.Geometry (radius_pos radius_neg radius_smul radius_sq reflection_apply
  reflection_orthogonal)
open Current.SpinOne (inversion_nonzero inversion_twice)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {a : Block} {q x : Point 2} {r : Spacing}

local notation "G" => magneticExtension (normalizedKernel Q)

private theorem half_twice : double halfUnit = unit :=
  Subtype.ext (by norm_num [double,halfUnit,unit])

private theorem image_zero (Δ : ℝ) (a : Block) : image Δ 0 a = a.invert Δ := by
  have he : center Δ unit 0 a = a := by
    refine congrArg (fun f => Block.mk a.n a.l f) (funext fun i => ?_)
    apply SchwartzMap.ext
    intro y
    change unitTest Δ unit 0 (a.f i) y = a.f i y
    rw [unit_apply]
    simp only [unit,Real.one_rpow,inv_one,one_mul,one_smul,add_zero]
  exact congrArg (fun b => b.invert Δ) he

private theorem image_remote (hg : a.good) (ha : Within (chamber 0 halfUnit) a)
    (hx : r.val + radius x ≤ 2) : Within (remote x r) (image Δ 0 a) := by
  rw [image_zero]
  intro i
  refine ⟨(hg.invert Δ).compact i,fun y hy => ?_⟩
  obtain ⟨u,hu,rfl⟩ := (kelvin_acts Δ).support (hg i) hy
  have hu' : radius (u-0) < 1/2 := (ha i).2 hu
  rw [sub_zero] at hu'
  have hu₀ := radius_pos ((hg i).nonzero hu)
  have hi := radius_triangle (inversion u) 0 x
  rw [sub_zero,← neg_sub (inversion u) x,radius_neg,
    Insertion.Radial.inv_radius ((hg i).nonzero hu)] at hi
  simp only [sub_zero] at hi
  have hh : 2 < (radius u)⁻¹ := by
    rw [← one_div,lt_div_iff₀ hu₀]
    linarith only [hu']
  change r.val < radius (inversion u-x)
  linarith only [hi,hh,hx]

private theorem zoom_good (hq : q ≠ 0) (hg : a.good) (ha : Within (remote q unit) a) :
    (zoom Δ q hq a).good := by
  have hi := (center_good (Δ := Δ) ha).invert Δ
  intro i
  refine ⟨placeTest_compact _ _ _ (hi.compact i),fun hy => ?_⟩
  obtain ⟨v,hv,he⟩ := placeTest_support Δ (spread q hq) q (hi.compact i) hy
  obtain ⟨u,hu,rfl⟩ := image_footprint (Δ := Δ) ha i hv
  have hn : u ≠ q := by
    intro hn
    have ht := (ha i).2 hu
    change (1:ℝ) < radius (u-q) at ht
    exact (not_lt_of_ge zero_le_one) (by simpa [hn,QFTInfra.Foundation.radius] using ht)
  change Compression.transform q u = 0 at he
  have hh : 0 < radius (Compression.transform q u) := by
    rw [Compression.radius_eq hq hn]
    exact div_pos (mul_pos (radius_pos hq) (radius_pos ((hg i).nonzero hu)))
      (radius_pos (sub_ne_zero.mpr hn))
  exact (not_lt_of_ge (show radius (0:Point 2) ≤ 0 by simp [QFTInfra.Foundation.radius]))
    (he ▸ hh)

private theorem reflect_smul (q : Point 2) {c : ℝ} (hc : 0 < c) (hq : q ≠ 0) :
    reflection (c • q) = reflection q := by
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  rw [reflection_apply,reflection_apply,radius_smul hc.le,smul_dotProduct,smul_eq_mul,smul_smul]
  congr 2
  field_simp [hc.ne',(radius_pos hq).ne']

private theorem fixed_reflection (hd₀ : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (hq : q ≠ 0) : spatial G Δ (reflection q) z = z := by
  let v := (radius q)⁻¹ • q
  have hq₀ := radius_pos hq
  have hv : radius v = 1 := by
    rw [show v = (radius q)⁻¹ • q from rfl,radius_smul (inv_nonneg.mpr hq₀.le),
      inv_mul_cancel₀ hq₀.ne']
  have he := flip s ho hd₀ hz hl hv
  rwa [show reflection v = reflection q from reflect_smul q (inv_pos.mpr hq₀) hq] at he

private theorem in_unit_word (ha : Within (chamber 0 unit) a) (hg : a.good) :
    Stress.Shear.Net.Window.Interior a :=
  ⟨hg,fun i y hy => by simpa only [sub_zero] using (show radius (y-0) < 1 from (ha i).2 hy)⟩

private theorem half_inside :
    (chamber (0 : Point 2) halfUnit) ⊆ chamber 0 unit := by
  intro y hy
  exact (show radius (y-0) < 1/2 from hy).trans (by norm_num [unit])

private theorem raw_chamber (r : Spacing) (ha : Within (chamber 0 r) a) :
    raw s.regular.products a ∈ Radial.interior Q 0 r := by
  rw [Radial.interior,regionSpace_ball s.regular.products s.regular s.moments]
  exact raw_mem _ ha

/-- Covariance of the physical pairing with a magnetic word under
unit inversion about the observation center. -/
theorem inverse_word (hd₀ : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (hq : 3 < radius q) (hr : r.val + radius (inversion q) ≤ 2)
    (ha : Within (chamber 0 halfUnit) a) (hg : a.good) :
    ⟪emission s h d z (inversion q) r,raw s.regular.products (image Δ 0 a)⟫ =
      radius q ^ (2*d) * ⟪insertion s h z q unit,raw s.regular.products a⟫ := by
  have hd : 2*halfUnit.val+2 < radius q := by norm_num [halfUnit]; exact hq
  have hn := away hd
  have hb := image_remote (Δ := Δ) hg ha hr
  have hw := ha.mono (separate hd)
  have hc : Within (chamber 0 unit) (zoom Δ q hn a) := half_twice ▸ zoom_support hd ha
  have hgood := zoom_good (Δ := Δ) hn hg hw
  have ht := twist_interior (reflection_orthogonal hn) (in_unit_word hc hgood)
  let b : Atom := ⟨_,ht⟩
  have he : raw s.regular.products (image Δ (inversion q) (image Δ 0 a)) ∈
      Radial.interior Q 0 unit := by
    rw [double_image hn hg hw hb]
    have he : (inside s unit b).val = raw s.regular.products b.val :=
      congrArg (raw s.regular.products) (Block.place_id b.val Δ)
    exact he ▸ (inside s unit b).property
  have hz' := mem_eigen.mp hz.1
  rw [emission_inversion s h z hb,
    ← answer_agrees s h hz' (image_inside s hb) he,
    double_image hn hg hw hb,answer_congr s h (response_twist s h (reflection_orthogonal hn)
      (fixed_reflection s ho hd₀ hz hl hn) hc hgood)]
  exact (answer_zoom s h hz' hl hn hw (raw_chamber s unit hc)).symm

/-- The unit-sphere inward reading of an arbitrary observation
in the half-radius ball pairs by the same covariance identity. -/
theorem inverse_pair (hd₀ : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (hq : 3 < radius q) (hr : r.val + radius (inversion q) ≤ 2)
    (U : Radial.interior Q 0 unit) (hU : U.val = emission s h d z (inversion q) r)
    (F : Radial.interior Q 0 halfUnit) :
    ⟪Radial.inward s 0 unit U,
      Radial.inward s 0 unit ⟨F.val,Shear.Net.Law.localSpace_mono _ _ (by norm_num [halfUnit,unit])
        F.property⟩⟫ = radius q ^ (2*d) * ⟪insertion s h z q unit,F.val⟫ := by
  let I : Radial.interior Q 0 halfUnit →ₗ[ℝ] Radial.interior Q 0 unit :=
    Submodule.inclusion (Shear.Net.Law.localSpace_mono _ _ (by norm_num [halfUnit,unit]))
  let T := (Radial.inward s 0 unit).comp (I.mkContinuous 1 fun X => by simp [I,Submodule.inclusion])
  change ⟪Radial.inward s 0 unit U,T F⟫ = _
  have hs := placed_total s.regular s.moments Δ 0 halfUnit
  have he (b : Atom) :
      ⟪Radial.inward s 0 unit U,T (inside s halfUnit b)⟫ =
        radius q ^ (2*d) * ⟪insertion s h z q unit,(inside s halfUnit b).val⟫ := by
    let a := b.val.place Δ halfUnit 0
    obtain ⟨ha,hg⟩ := placed_in Δ halfUnit b
    let c : Atom := ⟨a,in_unit_word (ha.mono half_inside) hg⟩
    have hc : (inside s halfUnit b).val =
        Shear.Net.Window.placed s.regular.products Δ 0 unit c :=
      congrArg (raw s.regular.products) (Block.place_id c.val Δ).symm
    have hcv : reflected s.regular.products Δ 0 unit c =
        raw s.regular.products (image Δ 0 a) := by
      rw [reflected,image_zero]
      exact congrArg (raw s.regular.products) (Block.place_id (a.invert Δ) Δ)
    have ht : T (inside s halfUnit b) = atom Q Δ c :=
      Radial.inward_single s 0 unit _ c hc
    rw [ht,atom,← Radial.inward_inner s 0 unit U c,hU,hcv]
    exact inverse_word s h ho hd₀ hz hl hq hr ha hg
  let P := Stress.Shear.Net.Packet.inclusion (S := Radial.interior Q 0 halfUnit) hs
  have hc : Continuous (fun X : Radial.interior Q 0 halfUnit => ⟪Radial.inward s 0 unit U,T X⟫) :=
    continuous_const.inner T.continuous
  refine (Stress.Shear.Net.Packet.inclusion_dense hs).induction_on
    (p := fun X => ⟪Radial.inward s 0 unit U,T X⟫ =
      radius q ^ (2*d) * ⟪insertion s h z q unit,X.val⟫) F
    (isClosed_eq hc (continuous_const.mul (continuous_const.inner continuous_subtypeVal))) ?_
  intro w
  have hp : P w = ∑ i ∈ w.support, w i • inside s halfUnit i := by
    apply Subtype.ext
    change Finsupp.linearCombination ℝ _ w = _
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul]
    rfl
  change ⟪Radial.inward s 0 unit U,T (P w)⟫ =
    radius q ^ (2*d) * ⟪insertion s h z q unit,(P w).val⟫
  rw [hp]
  simp only [map_sum,map_smul,inner_sum,real_inner_smul_right,he,
    Submodule.coe_sum,Submodule.coe_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
