module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly.Frame
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Prepare
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Result
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Origin

/-! Choose the outer starting level after fixing the horizon. This
preserves the reference calibration and both scalar estimates along
the same peak sequence. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly

open Filter PhaseDiagram QuantumFieldTheory.SpinField
open Critical Planar.Scaling
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Projection (mesh rebase)

local notation "ν" => XY.freeState betaChi

variable {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2} {ρ τ δ : ℝ}

set_option maxHeartbeats 800000 in
theorem exterior (hd : Small.Density betaChi) (hS : IsRawField S) (hf : f ≠ 0)
    (T : Trajectory ν hS f ρ τ) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f (mesh (rebase T.s T.n) T.J) Q)
    (hδ : 11/4 < δ) (hgap : δ < ρ) (hρ : ρ ≤ 95/32) :
    ∃ t, Contradiction.Input betaChi (T.frame t) T.s T.n T.J
      (fun i => Orbit.window ν hS f (T.pos i)) ρ ((2:ℝ)^δ) := by
  have hδ' := hgap.trans_le hρ
  have hpos := (by norm_num : (0:ℝ) < 11/4).trans (hδ.trans hgap)
  obtain ⟨hs,hc,hi⟩ := Projection.window_initial free_at_chi hS hf T.pos T.grow
  obtain ⟨c,C,hcC⟩ := Orbit.reference_window free_at_chi hS hf (base_pos T.pos T.n)
    (Projection.rebase_late T.grow T.n) hδ hδ'.le T.far T.forward
  obtain ⟨t,ht,href⟩ := ((eventually_ge_atTop 2).and hcC).exists
  refine ⟨t,Contradiction.prepare hd hS hf T.grow (hs.and hc) hi T.peak ?_
    (T.scale t) (base_pos T.pos T.n) ?_ T.far T.forward ht hδ hδ' hgap hpos.le hρ
    href hQ h ?_ ?_⟩
  · exact Eventually.of_forall fun _ _ => rfl
  · exact fun _ => mul_assoc ..
  · exact fun _ => rfl
  · intro i
    simp only [Trajectory.frame]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly
