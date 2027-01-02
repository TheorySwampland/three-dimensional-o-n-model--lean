module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Linarith

/-! Separation is checked on the same mesh as the local probes. The cutoff on the mesh is chosen after the finite family of centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong
open Critical.Interaction (radius)
open scoped Classical Topology

local notation "Φ" => Field 2
local notation "Ω" => SpinConfiguration 2

variable {μ Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Δ : ℝ}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Set (Point 2)} {X Y : Field 2 → ℝ}

open Planar.Recovery (location)
open Annulus (region beyond)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection translate)
variable {T : ℝ} {b r R : Spacing} {m : ℕ}

open Stress.Fixed.Gap.Compact (ApartAt)

theorem lattice_dist (b : Spacing) (x y : Site) :
    dist (location b x) (location b y) = b.val * dist x y := by
  have he : location b x - location b y = location b (x - y) := by
    ext i
    simp [location,mul_sub]
  rw [dist_eq_norm,dist_eq_norm,he]
  exact norm_sample_site b (x-y)

theorem round_apart (ha : Vanishing a) {x y : Point 2}
    (h : 30 * (r.val + R.val) < Critical.Interaction.radius (x - y)) :
    ∀ᶠ k in atTop, 10 * ((extent (a k) r:ℝ) + extent (a k) R) <
      dist (snap (a k) x) (snap (a k) y) := by
  have hd : 10 * (r.val+R.val) < dist x y := by
    rw [dist_eq_norm]
    linarith only [h,Collision.Ring.radius_le_two_norm (x-y),show 0 < r.val from r.property,show 0 < R.val from R.property]
  have ht := (((round_radius ha r).add (round_radius ha R)).const_mul 10).eventually_lt
    ((round_center ha x).dist (round_center ha y)) hd
  filter_upwards [ht] with k hk
  rw [lattice_dist,← mul_add,mul_left_comm (10:ℝ)] at hk
  exact (mul_lt_mul_iff_right₀ (a k).property).mp hk

theorem mesh_apart (ha : Vanishing a) {x : Fin m → Point 2} {r : Fin m → Spacing}
    (h : Pairwise fun i j => 30 * ((r i).val + (r j).val) < Critical.Interaction.radius (x i - x j)) :
    ∀ᶠ k in atTop, ApartAt (fun i => snap (a k) (x i)) (fun i => extent (a k) (r i)) := by
  have hi (i j : Fin m) :
      ∀ᶠ k in atTop, i ≠ j → 10 * ((extent (a k) (r i):ℝ) + extent (a k) (r j)) <
        dist (snap (a k) (x i)) (snap (a k) (x j)) := by
    by_cases hh : i = j
    · exact .of_forall fun _ hne => (hne hh).elim
    exact (round_apart ha (h hh)).mono fun _ hk _ => hk
  exact (eventually_all.mpr fun i => eventually_all.mpr (hi i)).mono
    fun _ hk i j he => hk i j he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
