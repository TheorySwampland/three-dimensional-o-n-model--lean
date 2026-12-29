module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Compression
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The returned Kelvin windows converge pointwise to a single
orthogonal reflection as the pole goes to infinity along a
converging sequence of directions. -/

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

private theorem power (Δ : ℝ) (r : Spacing) (v : Point 2) :
    r.val^(Δ-3) * radius ((rev r).val • v)^(2*Δ-6) = (radius v^2/r.val)^(Δ-3) := by
  have hr : 0 < r.val := r.property
  rw [show 2*Δ - 6 = ((2:ℕ):ℝ)*(Δ-3) by push_cast; ring,
    Real.rpow_natCast_mul (show 0 ≤ radius _ from Real.sqrt_nonneg _),
    ← Real.mul_rpow hr.le (sq_nonneg _),Geometry.radius_smul (rev r).property.le]
  congr 1
  change r.val * (r.val⁻¹ * radius v)^2 = _
  field_simp

theorem zoom_entry (hx : x ≠ 0) (ha : Within (remote x unit) a)
    (i : Fin a.n) (y : Point 2) :
    (zoom Δ x hx a).f i y = (Compression.factor x y)^(Δ-3) * a.f i (Compression.transform x y) := by
  have hg : UniqueCFT.Kelvin.Good (unitTest Δ unit x (a.f i)) :=
    center_good (Δ := Δ) ha i
  let r := spread x hx
  change placeTest Δ r x (kelvin Δ (unitTest Δ unit x (a.f i))) y = _
  rw [placeTest_apply]
  change r.val^(Δ-3) * kelvin Δ (unitTest Δ unit x (a.f i)) ((rev r).val • (y-x)) = _
  rw [kelvin_acts Δ _ hg,inv_scale,unit_apply,Geometry.interaction_radius,← mul_assoc,
    power]
  simp only [unit,Real.one_rpow,inv_one,one_mul,one_smul]
  rfl

theorem entry_limit (Δ : ℝ) {x : ℕ → Point 2} {u : Point 2}
    (hd : Tendsto (fun n => radius (x n)) atTop atTop)
    (hu : Tendsto (fun n => (radius (x n))⁻¹ • x n) atTop (𝓝 u))
    (hn : radius u = 1) (hs : ∀ n, 2*r.val+2 < radius (x n))
    (ha : Within (chamber 0 r) a) (i : Fin a.n) (y : Point 2) :
    Tendsto (fun n => (zoom Δ (x n) (away (hs n)) a).f i y) atTop
      (𝓝 (a.f i ((reflection u).mulVec y))) := by
  obtain ⟨h₁,h₂⟩ := Compression.limit hd hu hn y
  have ht := (h₂.rpow_const (by left; exact one_ne_zero : (1:ℝ) ≠ 0 ∨ 0 ≤ Δ-3)).mul
    (((a.f i).continuous.tendsto _).comp h₁)
  rw [Real.one_rpow,one_mul] at ht
  exact ht.congr fun n => (zoom_entry (Δ := Δ) (away (hs n)) (ha.mono (separate (hs n))) i y).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
