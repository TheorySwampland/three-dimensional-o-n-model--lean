module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Plateau
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! Bound every returned test by a compact window chosen once
for the entire family of sufficiently distant insertion points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open QFTInfra.Foundation (radius)
open NonGaussian (betaChi)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open Stress.Insertion.Radial (Eigen Lowest UnitRadius flow flow_symm)
open Annulus.Symmetry.Physical.Translation (Represents dense shift test_pair)
local notation "G" => magneticExtension (normalizedKernel Q)
variable (h : Joint Q) {z : space Q Δ} {r R : Spacing}

open QFTInfra.CFT (inversion)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_image placeTest_apply kelvin kelvin_acts)
open Stress.Shear.Net.Window (raw unitTest unit_apply unit_support unplace Interior)
open Current.Lattice.Unique (Within)
open Recovery.Layer.Match.Sphere (rev)

open Stress.Multiple.Expansion.Window (placeTest_compact placeTest_support)
open Current.Lattice.Unique (regionSpace_ball)
variable {x : Point 2} {a : Block}

open Compression (factor transform)
open Recovery.Layer.Match.Sphere (inv_scale)

theorem entry_bound (Δ : ℝ) (ha : Within (chamber 0 r) a) (i : Fin a.n) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧
      ∀ x : Point 2, 4*r.val+2 < radius x → ∀ (hx : x ≠ 0) (y : Point 2),
      |(zoom Δ x hx a).f i y| ≤ |g y| := by
  have hh : ContinuousOn (fun t : ℝ => t^(Δ-3)) (Set.Icc (1/4:ℝ) 4) :=
    continuousOn_id.rpow_const fun t ht => Or.inl
      ((show (0:ℝ) < 1/4 by norm_num).trans_le ht.1).ne'
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  obtain ⟨C,hC⟩ := (ha i).1.exists_bound_of_continuous (a.f i).continuous
  let A := Metric.closedBall (0 : Point 2) (2*r.val)
  obtain ⟨g,hg,_,_,_,hg'⟩ := Current.Lattice.Unique.exists_plateau
    (isCompact_closedBall (0 : Point 2) (2*r.val)) isOpen_univ (Set.subset_univ A)
  refine ⟨(B*C) • g,hg.comp_left (g := fun z : ℝ => B*C*z) (mul_zero _),?_⟩
  intro x hd hx y
  by_cases hy : (zoom Δ x hx a).f i y = 0
  · rw [hy,abs_zero]
    exact abs_nonneg _
  have hd' : 2*r.val+2 < radius x := by linarith only [hd,show 0 < r.val from r.property]
  have hs := (zoom_support (Δ := Δ) hd' ha i).2 (subset_tsupport _ hy)
  change radius (y-0) < 2*r.val at hs
  rw [sub_zero] at hs
  have hm : y ∈ A := by
    rw [show A = _ from (rfl : A = Metric.closedBall (0 : Point 2) (2*r.val)),
      Metric.mem_closedBall,dist_zero_right]
    exact (Collision.norm_le_radius y).trans hs.le
  have ht := hB _ (Compression.factor_bound (show 2 * radius y < radius x by
    linarith only [hd,hs]))
  change _ ≤ |B*C*g y|
  rw [hg'.self_of_nhdsSet y hm,mul_one,zoom_entry hx (ha.mono (separate hd')),abs_mul]
  refine le_trans ?_ (le_abs_self _)
  have hb : 0 ≤ B := (norm_nonneg _).trans ht
  exact mul_le_mul ht (hC _) (abs_nonneg _) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
