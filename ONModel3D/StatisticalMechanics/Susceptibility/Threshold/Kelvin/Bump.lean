module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Chord
import NonzeroQFT.RegularityBump

/-! Smooth positive tests of mass one near a given magnetic point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin

open QuantumFieldTheory.SpinField Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Geometry
open Planar.Stress.Shear.Net.Window (Atom)
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (unitBumpTest isUnitBumpAt_unitBumpTest)

structure Bump (z : Point 2) (r : ℝ) where
  g : RealTest
  compact : HasCompactSupport ⇑g
  nonneg : ∀ x, 0 ≤ g x
  integral : (∫ x, g x) = 1
  support : ∀ x ∈ tsupport ⇑g, dist x z < r

variable {z : Point 2} {r : ℝ}

theorem Bump.exists (z : Point 2) (hr : 0 < r) : Nonempty (Bump z r) := by
  let g := unitBumpTest z (r/2) (half_pos hr)
  have h := isUnitBumpAt_unitBumpTest z (r/2) (half_pos hr)
  refine ⟨g,h.hasCompactSupport,h.nonneg,h.mass,fun x hx => ?_⟩
  exact (Metric.mem_closedBall.mp (closure_minimal h.support Metric.isClosed_closedBall hx)).trans_lt
    (half_lt_self hr)

theorem Bump.range (h : Bump z r) (hz : radius z = 1/2) (hr : r < 1/16)
    {x : Point 2} (hx : x ∈ tsupport ⇑h.g) :
    3/8 < radius x ∧ radius x < 5/8 := by
  have hs := h.support x hx
  rw [dist_eq_norm] at hs
  have hd := Planar.Scaling.Collision.Ring.radius_le_two_norm (x-z)
  rw [interaction_radius] at hd
  have h₁ := Fixed.Shell.Plane.radius_sub x z
  have h₂ := Fixed.Shell.Plane.radius_sub z x
  rw [← neg_sub x z,radius_neg] at h₂
  constructor <;> linarith only [hs,hd,h₁,h₂,hz,hr]

theorem Bump.inside (h : Bump z r) (hz : radius z = 1/2) (hr : r < 1/16)
    {x : Point 2} (hx : x ∈ tsupport ⇑h.g) : x ≠ 0 ∧ radius x < 1 := by
  obtain ⟨hl,hu⟩ := h.range hz hr hx
  refine ⟨?_,hu.trans (by norm_num)⟩
  rintro rfl
  norm_num [radius] at hl

def atom (h : Bump z r) (hz : radius z = 1/2) (hr : r < 1/16) : Atom :=
  ⟨⟨1,fun _ => 0,fun _ => h.g⟩,
    fun _ => ⟨h.compact,fun hx => (h.inside hz hr hx).1 rfl⟩,
    fun _ _ hx => (h.inside hz hr hx).2⟩

def normal (Δ : ℝ) : ℝ := Real.sqrt 2 * (1/2:ℝ)^(-Δ)

theorem normal_pos (Δ : ℝ) : 0 < normal Δ := by
  unfold normal
  positivity

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin
end
