module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Surface
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Charge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! A separated positive and negative spin pair in the axial unit.
Inversion on a common sphere changes the separation by a scalar
fixed by the product of the two radii. No scaling law is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction Collision Filter NonGaussian
open QFTInfra.Foundation (Point Config)
open Reflect (channel sites sites_eq scaled channel_eq)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {a b : Point 2} {s : ℝ}

theorem inverse_distance (hs : 0 < s)
    (ha : radius a = (Real.sqrt s)⁻¹) (hb : radius b = (Real.sqrt s)⁻¹) :
    radius (UniqueCFT.Kelvin.inv a - UniqueCFT.Kelvin.inv b) = s * radius (a - b) := by
  change radius ((radius a ^ 2)⁻¹ • a - (radius b ^ 2)⁻¹ • b) = _
  rw [ha, hb, inv_pow, Real.sq_sqrt hs.le, inv_inv, ← smul_sub]
  exact Stress.Geometry.radius_smul hs.le _

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

private theorem two_lattice (t : ℝ) (f : Point 2 → Site) :
    channel (scaled ν t f) ![true,false] ![a,b] = Fuse.pair (scaled ν t f) a b := by
  rw [channel_eq hν, Fuse.pair_scaled hν, Fuse.edge]
  change t ^ 2 * (siteMoment ν [f a] [f b]).re = _
  rw [siteMoment_singleton hν, Complex.ofReal_re]

theorem two_channel (ha : Visible.Samples ν Q) (hne : a ≠ b) :
    channel (normalizedKernel Q) ![true,false] ![a,b] =
      Fuse.pair (normalizedKernel Q) a b := by
  obtain ⟨_,_,ht⟩ := ha
  refine tendsto_nhds_unique_of_eventuallyEq
    (ht.charge _ (Matrix.injective_pair_iff_ne.mpr hne)) (Fuse.tendsto_pair ht hne) ?_
  filter_upwards with j
  rw [sites_eq]
  exact two_lattice hν _ _

variable (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hu : 0 < line Q 1)
include hS hp hQ

theorem pair_read (hne : a ≠ b) :
    Fuse.pair (normalizedKernel Q) a b =
      ((2:ℝ) * (Real.sqrt (line Q 1))⁻¹ ^ 2) * line Q (radius (a - b)) := by
  rw [Fuse.pair, normalizedKernel, radial hν hS hp hQ hne, mul_assoc]

include hu in
theorem two_positive {x : Config 2 2} (hi : Function.Injective x) :
    0 < channel (normalizedKernel Q) ![true,false] x := by
  have he : x = ![x 0,x 1] := by funext i; fin_cases i <;> rfl
  have hn : x 0 ≠ x 1 := hi.ne (by decide)
  rw [he, two_channel hν (Visible.samples hν hS hp hu hQ) hn, pair_read hν hS hp hQ hn]
  exact mul_pos (mul_pos two_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr hu)) 2))
    (Visible.positive hν hS hp hQ hu _ (radius_pos (sub_ne_zero.mpr hn)))

include hu in
theorem inverted_ratio (hs : 0 < s)
    (ha : radius a = (Real.sqrt s)⁻¹) (hb : radius b = (Real.sqrt s)⁻¹) (hn : a ≠ b) :
    Fuse.pair (normalizedKernel Q) (UniqueCFT.Kelvin.inv a) (UniqueCFT.Kelvin.inv b) /
      Fuse.pair (normalizedKernel Q) a b =
    line Q (s * radius (a - b)) / line Q (radius (a - b)) := by
  have hn' := UniqueCFT.Kelvin.inv_bijective.1.ne hn
  rw [pair_read hν hS hp hQ hn', pair_read hν hS hp hQ hn, inverse_distance hs ha hb,
    mul_div_mul_left _ _ (mul_pos two_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr hu)) 2)).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
