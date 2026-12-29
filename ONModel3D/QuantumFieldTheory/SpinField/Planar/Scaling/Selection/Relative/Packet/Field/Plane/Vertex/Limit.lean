module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Direction
import Mathlib.Tactic.Linarith

/-! The asymptotic coefficient at large distance is the actual
cubic radial reading. It is independent of direction on the fixed
space and extends to all interior observations by one norm bound. -/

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

open Equator.Rigid.Special.Interior (twist twist_apply twist_support twist_interior twist_place packet_turn)
open Stress.Insertion.Radial (spatial spatial_inner)
variable {B : Tensor}

open Annulus.Symmetry (fixedEigen mem_eigen)
open Stress.Shear.Net.Window (placed_total)
variable (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {w : ℕ → Point 2} {u : Point 2}

theorem angular (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z)
    (hd : Tendsto (fun n => radius (w n)) atTop atTop)
    (hu : Tendsto (fun n => (radius (w n))⁻¹ • w n) atTop (𝓝 u))
    (hn : radius u = 1) (hs : ∀ n, 4*r.val+2 < radius (w n))
    (ha : Within (chamber 0 r) a) (hg : a.good) :
    Tendsto (fun n => radius (w n)^6 *
      ⟪insertion s h z (w n) unit,raw s.regular.products a⟫) atTop
      (𝓝 (response s h z r (raw s.regular.products a))) := by
  have he := mem_eigen.mp hz.1
  have ht := ((response s h z (double r)).continuous.tendsto _).comp (word_limit s hd hu hn hs ha)
  have hr : r.val ≤ (double r).val := le_mul_of_one_le_left r.property.le one_le_two
  have hb : chamber 0 r ⊆ chamber 0 (double r) := fun _ hy => lt_of_lt_of_le hy hr
  have hx : raw s.regular.products a ∈ Radial.interior Q 0 r := by
    rw [Radial.interior,regionSpace_ball s.regular.products s.regular s.moments]
    exact Current.Lattice.Unique.raw_mem _ ha
  rw [response_twist s h _ (flip s ho hz hl hn) (ha.mono hb) hg,
    response_grow s h he hr hx] at ht
  exact ht.congr fun n => (zoom_pair s h he hl (away (large (hs n)))
    (ha.mono (separate (large (hs n)))) (zoom_inside s (large (hs n)) ha)).symm

theorem placed_in (Δ : ℝ) (r : Spacing) (a : Atom) :
    Within (chamber 0 r) (a.val.place Δ r 0) ∧ (a.val.place Δ r 0).good := by
  have h (i : Fin a.val.n) : HasCompactSupport ⇑(placeTest Δ r 0 (a.val.f i)) :=
    placeTest_compact _ _ _ (a.property.1.compact i)
  constructor
  · intro i
    refine ⟨h i,?_⟩
    intro y hy
    obtain ⟨v,hv,rfl⟩ := placeTest_support Δ r 0 (a.property.1.compact i) hy
    change radius (r.val • v + 0 - 0) < r.val
    rw [add_sub_cancel_right,Geometry.radius_smul r.property.le]
    exact (mul_lt_iff_lt_one_right r.property).mpr (a.property.2 i v hv)
  intro i
  refine ⟨h i,fun hy => ?_⟩
  obtain ⟨v,hv,he⟩ := placeTest_support Δ r 0 (a.property.1.compact i) hy
  change r.val • v + 0 = 0 at he
  rw [add_zero] at he
  exact smul_ne_zero r.property.ne' ((a.property.1 i).nonzero hv) he

theorem ray (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z)
    (hd : Tendsto (fun n => radius (w n)) atTop atTop)
    (hu : Tendsto (fun n => (radius (w n))⁻¹ • w n) atTop (𝓝 u))
    (hn : radius u = 1) (hs : ∀ n, 4*r.val+2 < radius (w n))
    {F : Radial.Ambient Q} (hF : F ∈ Radial.interior Q 0 r) :
    Tendsto (fun n => radius (w n)^6 * ⟪insertion s h z (w n) unit,F⟫) atTop
      (𝓝 (response s h z r F)) := by
  let U (n : ℕ) := radius (w n)^6 • innerSL ℝ (insertion s h z (w n) unit)
  have hc : 0 ≤ (2*r.val)^3*‖z‖ :=
    mul_nonneg (pow_nonneg (mul_nonneg zero_le_two r.property.le) _) (norm_nonneg _)
  refine extend (U := U) (V := response s h z r)
    (placed_total s.regular s.moments Δ 0 r) hc ?_ ?_ hF
  · intro n X hX
    rw [Real.norm_eq_abs]
    exact uniform s h (mem_eigen.mp hz.1) hl (large (hs n)) hX
  intro b
  exact angular s h ho hz hl hd hu hn hs (placed_in Δ r b).1 (placed_in Δ r b).2

theorem distant_read (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z)
    {F : Radial.Ambient Q} (hF : F ∈ Radial.interior Q 0 r) :
    Tendsto (fun x : Point 2 => radius x^6 * ⟪insertion s h z x unit,F⟫)
      (comap radius atTop) (𝓝 (response s h z r F)) := by
  apply distant
  intro x hd u hn hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hd.eventually (eventually_gt_atTop (4*r.val+2)))
  apply (tendsto_add_atTop_iff_nat N).mp
  exact ray s h ho hz hl (w := fun n => x (n+N)) (hd.comp (tendsto_add_atTop_nat N))
    (hu.comp (tendsto_add_atTop_nat N)) hn (fun n => hN _ (Nat.le_add_left N n)) hF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
