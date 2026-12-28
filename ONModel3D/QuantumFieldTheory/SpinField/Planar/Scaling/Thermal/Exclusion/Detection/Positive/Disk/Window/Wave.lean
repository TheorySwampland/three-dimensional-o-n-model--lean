module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Real

/-! The two conditional square roots in a finite test window.
One uses the fixed rim and the other uses all the observed spins
outside the core. -/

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

def home : Test (Patch n) :=
  ⟨fun q => root S (separate S (small hn q)).1 (separate S (small hn q)).2,
    ((root S).continuous.comp ((separate S).continuous.comp
      (small hn).continuous).fst).eval ((separate S).continuous.comp (small hn).continuous).snd⟩

def wave : Test (Patch n) :=
  ⟨fun q => Real.sqrt (marginal n q / erased S hn q),
    ((marginal n).continuous.div (erased S hn).continuous
      (fun q => (erased_pos S hn q).ne')).sqrt⟩

theorem home_pos (q : Config (Patch n)) : 0 < home S hn q := root_pos S _ _

theorem wave_pos (q : Config (Patch n)) : 0 < wave S hn q :=
  Real.sqrt_pos.mpr (div_pos (marginal_pos n _) (erased_pos S hn _))

theorem wave_density (q : Config (Patch n)) :
    wave S hn q ^ 2 * erased S hn q = marginal n q := by
  have he := erased_pos S hn q
  rw [wave,ContinuousMap.coe_mk,Real.sq_sqrt
    (div_nonneg (marginal_pos n q).le he.le),div_mul_cancel₀ _ he.ne']

theorem wave_unit (q : Config (Patch n)) :
    mean (coreIn S hn) (wave S hn * wave S hn) q = 1 := by
  refine (mul_right_cancel₀ (erased_pos S hn q).ne') ?_
  rw [one_mul]
  change (∫ x, (wave S hn * wave S hn) (substitute (coreIn S hn) (q,x))
      ∂prior (Core S)) * erased S hn q = _
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [ContinuousMap.mul_apply,← sq]
  rw [← wave_density S hn (substitute (coreIn S hn) (q,x))]
  simp only [erased,mean_at]

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
