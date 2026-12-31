module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Trajectory
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Arrival
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Endpoint

/-! Combine the two vector coefficients on one trajectory. Reflection
invariance of the initial window gives the odd sector. Both cancellations
hold before extracting the four separated kernels. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction

open Filter PhaseDiagram Synchronous Determinant QuantumFieldTheory.SpinField
open Critical Planar.Scaling
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)

variable {S : LatticeFamily} {f : RealTest} {F : ℕ → Determinant.Frame} {ρ τ B : ℝ}

local notation "ν" => XY.freeState betaChi

set_option maxRecDepth 3000 in
theorem trajectory (hd : Small.Density betaChi) (hS : IsRawField S) (hf : f ≠ 0)
    (hτ : 0 < τ) (hτ' : τ ≤ 95/32) (T : Assembly.Trajectory ν hS f ρ τ)
    (h : Input betaChi F T.s T.n T.J (fun i => Orbit.window ν hS f (T.pos i)) ρ B) :
    False := by
  obtain ⟨c,b,hbc,ht⟩ := Vector.trajectory free_at_chi hS hf hτ hτ' T h.initial
  refine at_chi hd h T.inside ?_
  intro d
  have hp (o : Bool) : Pairing.Inner betaChi T.s T.n (fun i => Orbit.window ν hS f (T.pos i))
      T.k d o (if o then b else c) :=
    Pairing.arrive (d := d) (o := o) (c := if o then b else c)
      (X := fun i => Orbit.window ν hS f (T.pos i))
      Moment.Leg.critical axial_power hτ.le hτ' h.grow h.peak.scale h.support
      h.initial T.inside (Magnetic.wall_at free_at_chi o)
      (.of_forall fun i => ⟨Orbit.window_scalar ν hS f (T.pos i),
        Pairing.window_reflect ν hS f (T.pos i) d⟩) (ht d o)
  exact ⟨b,c,hbc.ne,hp false,hp true⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction
