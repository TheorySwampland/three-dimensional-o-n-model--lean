module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Emission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Transport

/-! Kelvin inversion carries a low insertion to the inverse point even
for a small exterior aperture. The factor is twice the energy power
of the original distance. -/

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
open Stress.Insertion.Radial (Lowest Eigen spatial)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (raw)
open Stress.Shear.Net.Law (transpose_orthogonal)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Annulus.Symmetry.Physical.Translation (shift)
open Current.Lattice.Unique (Within regionSpace_ball raw_mem)
open Equator.Rigid.Special.Interior (twist twist_apply twist_image twist_support)
open Recovery.Layer.Match.Sphere (rev)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv)
open Stress.Geometry (reflection_orthogonal reflection_symm radius_pos radius_smul radius_mulVec)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {x : Point 2} {r R : Spacing} {a : Block}

local notation "G" => magneticExtension (normalizedKernel Q)

private theorem twist_window {B : Tensor} (hB : B.transpose * B = 1)
    (ha : Within (chamber 0 R) a) (hg : a.good) :
    Within (chamber 0 R) (a.map (twist hB)) ∧ (a.map (twist hB)).good := by
  let e := rotationPointEquiv B.transpose (transpose_orthogonal B hB)
  have hc (i : Fin a.n) : HasCompactSupport ⇑(twist hB (a.f i)) :=
    (ha i).1.comp_homeomorph e.toHomeomorph
  refine ⟨fun i => ⟨hc i,?_⟩,fun i => ⟨hc i,?_⟩⟩
  · intro y hy
    have h := (ha i).2 (twist_support hB (a.f i) hy)
    change radius (B.transpose.mulVec y-0) < R.val at h
    change radius (y-0) < R.val
    simpa only [sub_zero,radius_mulVec (transpose_orthogonal B hB)] using h
  intro hy
  have hh := twist_support hB (a.f i) hy
  apply (hg i).2
  simpa only [Set.mem_preimage,mulVec_zero] using hh

private theorem reflection_twice (a : Block) (hx : x ≠ 0) :
    (a.map (twist (reflection_orthogonal hx))).map (twist (reflection_orthogonal hx)) = a := by
  refine congrArg (fun f => Block.mk a.n a.l f) (funext fun i => ?_)
  apply SchwartzMap.ext
  intro y
  change twist (reflection_orthogonal hx) (twist (reflection_orthogonal hx) (a.f i)) y = a.f i y
  rw [twist_apply,reflection_symm,twist_image]

private theorem reflection_fixed (hd : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (hx : x ≠ 0) : spatial G Δ (reflection x) z = z := by
  let g : Spacing := ⟨(radius x)⁻¹,inv_pos.mpr (radius_pos hx)⟩
  have hf : radius (g.val • x) = 1 := by
    rw [radius_smul g.property.le,show g.val = (radius x)⁻¹ from rfl,
      inv_mul_cancel₀ (radius_pos hx).ne']
  have hh := flip s ho hd hz hl hf
  rwa [reflection_place g x hx] at hh

private theorem word_inside (ha : Within (chamber 0 R) a) :
    raw s.regular.products a ∈ Radial.interior Q 0 R := by
  rw [Radial.interior,regionSpace_ball s.regular.products s.regular s.moments]
  exact raw_mem _ ha

private theorem zoom_at (hz : Eigen G Δ d z) (hl : Lowest z) (hx : x ≠ 0)
    (ha : Within (remote x r) a)
    (hR : raw s.regular.products (zoom Δ x hx a) ∈ Radial.interior Q 0 R) :
    answer s h d z R (raw s.regular.products (zoom Δ x hx a)) =
      radius x^(2*d) * ⟪emission s h d z x r,raw s.regular.products a⟫ := by
  have hi := image_inside s ha
  have he : raw s.regular.products (zoom Δ x hx a) =
      shift s x (place s 0 (spread x hx) (raw s.regular.products (image Δ x a))) := by
    rw [← place_shift,place_raw]
    rfl
  rw [he] at hR
  rw [he,answer_move s h hz hl x (scaled_chamber s _ _ hi) hR,answer_scale,
    emission_inversion s h z ha]
  exact congrArg (· * answer s h d z (rev r) (raw s.regular.products (image Δ x a)))
    (Real.rpow_natCast_mul (Real.sqrt_nonneg _) 2 d).symm

theorem emission_inversion_word (hd : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (hx : x ≠ 0) (hg : a.good) (ha : Within (remote x R) a)
    (hb : Within (remote (inversion x) r) (image Δ 0 a)) :
    ⟪emission s h d z (inversion x) r,raw s.regular.products (image Δ 0 a)⟫ =
      radius x^(2*d) * ⟪emission s h d z x R,raw s.regular.products a⟫ := by
  have he := double_image_at (Δ := Δ) hx hg ha hb
  have hw := image_within (Δ := Δ) hb
  have hg' := image_good_remote (Δ := Δ) hb
  have ht := twist_window (reflection_orthogonal hx) hw hg'
  rw [he,reflection_twice _ hx] at ht
  rw [emission_inversion s h z hb,he,answer_congr s h
    (response_twist s h (reflection_orthogonal hx) (reflection_fixed s ho hd hz hl hx) ht.1 ht.2)]
  exact zoom_at s h (mem_eigen.mp hz.1) hl hx ha (word_inside s ht.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
