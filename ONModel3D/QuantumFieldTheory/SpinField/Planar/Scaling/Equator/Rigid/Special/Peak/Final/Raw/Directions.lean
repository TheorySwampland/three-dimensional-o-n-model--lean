module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Mixed
import Mathlib.Tactic.Positivity

/-! The scaled and translated parameters meet the full directional
regularity hypothesis for the lattice estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (Window)
open Source.Gate (width width_pos scale)
open Final.Moment (Range MixedPrice MixedEstimate)
open scoped ContDiff Topology BoundedContinuousFunction

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {O : Set (FieldLaw 2)}
    {C K ε κ N ξ B : ℝ} {m : ℕ}

namespace Tile

theorem directions (k : ℕ) :
    ∃ D ≥ (1:ℝ), ∀ {P : Tile} {B}, Patch P.double B → B = Source.Gate.scale P.t P.s P.u P.center →
      ∀ x : Point 2, ‖x‖ ≤ 1 → Final.Moment.Directions k D B (P.family x) := by
  obtain ⟨D,hD,hd⟩ := Profile.controls k
  refine ⟨D,hD,?_⟩
  intro P B e hs x hx v hv j hj hj' V hV d
  have hh := hd e hs _ (half_norm hx hv) j hj hj' V hV
  let w := (1/2:ℝ) • (x+v)
  let g (y : Point 2) := iteratedFDeriv ℝ j
    (Profile.field P.t P.s P.u P.double.side P.center y) w V
  change (∀ y, |g y| ≤ D) ∧ ∀ y z, |g y - g z| ≤ D * (dist y z/B) at hh
  have he (y : Point 2) : d y = (1/2:ℝ)^j*g y := by
    unfold d
    rw [family_derivative (single e).curve]
    rfl
  have hm := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := j)
  constructor
  · intro y
    rw [he,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^j)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (hh.1 y)
  intro y z
  rw [he,he,← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^j)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (hh.2 y z)

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
