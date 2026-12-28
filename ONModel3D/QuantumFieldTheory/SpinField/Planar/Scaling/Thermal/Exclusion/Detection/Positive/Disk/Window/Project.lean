module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Wave

/-! Conditional rank-one projection on finite angles and the
scalar readout obtained from the two true conditional roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Window

open Split (Mask Core Base Outer separate paste radial density rim trial readings actual)
open Cross.Plane (State value agrees)

variable {n : ℕ} (S : Mask h) (hn : h ≤ n)

variable (f g : Test (Patch n))

def project (f g : Test (Patch n)) := f * mean (coreIn S hn) (f*g)

def result := project S hn (home S hn) (wave S hn)

def factor (q : Config (Patch n)) := result S hn q / wave S hn q

def readout : Test (Patch n) :=
  ⟨factor S hn,(result S hn).continuous.div (wave S hn).continuous
    (fun q => (wave_pos S hn q).ne')⟩

theorem readout_eq (q : Config (Patch n)) :
    readout S hn q * wave S hn q = result S hn q :=
  div_mul_cancel₀ _ (wave_pos S hn _).ne'

theorem factor_positive {f g : Test (Patch n)}
    (hf : ∀ q, 0 < f q) (hg : ∀ q, 0 < g q) (q : Config (Patch n)) :
    0 < project S hn f g q :=
  mul_pos (hf q) (mean_positive (coreIn S hn)
    (f := f*g) (fun a => mul_pos (hf a) (hg a)) q)

theorem mean_pull (g' : Test (Patch n)) (q : Config (Patch n)) :
    mean (coreIn S hn) (f * (g * mean (coreIn S hn) g')) q =
      mean (coreIn S hn) (f*g) q * mean (coreIn S hn) g' q := by
  let j := coreIn S hn
  change _ = (∫ x, (f*g) (substitute j (q,x)) ∂prior (Core S)) * _
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ContinuousMap.mul_apply,mean_at,mul_assoc,j]

theorem projection_test (hf : ∀ q, mean (coreIn S hn) (f*f) q = 1)
    (q : Config (Patch n)) :
    mean (coreIn S hn) (project S hn f g * project S hn f g) q =
      mean (coreIn S hn) (g * project S hn f g) q := by
  rw [project,mean_pull,mean_pull,mul_comm (f * mean (coreIn S hn) (f*g)) f,
    mean_pull,hf,one_mul,mul_comm g f]

theorem project_iterate :
    project S hn (home S hn) (project S hn (wave S hn) g) =
      readout S hn * project S hn (wave S hn) g := by
  refine ContinuousMap.ext fun q => ?_
  rw [project,project,ContinuousMap.mul_apply,mean_pull,ContinuousMap.mul_apply,
    ContinuousMap.mul_apply,← mul_assoc (readout S hn q),readout_eq]
  change _ = home S hn q * mean (coreIn S hn) (home S hn * wave S hn) q * _
  exact (mul_assoc ..).symm

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
