module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly.Exterior
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly.Far
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Trajectory
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! Regularity of every box test and the divergent free boundary
estimates cannot hold on the same row. The three exponents leave
strict gaps between the outer reference, the peak and the inner
history. No identification of different primary limits is required. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly

open PhaseDiagram QuantumFieldTheory.SpinField Critical Planar.Scaling
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)

set_option maxHeartbeats 800000 in
theorem no_regular {b : ℝ} (hb : 0 ≤ b)
    (hr : Response.Regular Response.Window.family b betaChi)
    (hd : Small.Density betaChi) : False := by
  let S : LatticeFamily := latticeField (fun _ => ⟨1,zero_lt_one⟩)
  have hS : IsRawField S := isLatticeField (N := 2) (fun _ => ⟨1,zero_lt_one⟩)
  obtain ⟨T,Q,hQ,h⟩ := select_far (ρ := 23/8) (τ := 47/16) free_at_chi hS plateau_ne_zero
    hr hb (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t,hF⟩ := exterior (δ := 45/16) hd hS plateau_ne_zero T hQ h
    (by norm_num) (by norm_num) (by norm_num)
  exact Contradiction.trajectory hd hS plateau_ne_zero (by norm_num) (by norm_num) T hF

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly
