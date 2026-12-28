module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.LongBound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Cluster

/-! The original-law scalar cutoff is controlled by the mean of the
uncentered one-root difference at fixed orientation and height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}
    {L a D q M : ℝ}

abbrev Public := Grid.Net.Public (Grid.heights N.k N.D)

def publicLaw : ProbabilityMeasure N.Public := Grid.Net.law (Grid.heights N.k N.D)

def singleTable (ν : Grid.Law) (b : Bool) (L : ℝ) (ω : N.Public) :
    Grid.Table (Grid.Net.Index N.k L) :=
  Grid.Net.table W ν (Grid.heights N.k N.D) N.k (N.length b) L ω

def singleRoot (ν : Grid.Law) (p : Part) (b : Bool) (L : ℝ) (ω : N.Public) : Observable :=
  Grid.root ν L p (N.singleTable W ν b L ω)

def clipCost (ν : Grid.Law) (p : Part) (b : Bool) (L : ℝ) (ω : N.Public) : ℝ :=
  ∫ σ, |N.singleRoot W ν p b (N.depth b) ω σ - N.singleRoot W ν p b L ω σ| ∂ν.toMeasure

theorem singleRoot_integrable (hν : IsFreeBoundaryState betaChi ν) (p : Part)
    (b : Bool) (hL : 1 ≤ L) :
    Integrable (fun x : N.Public × SpinConfiguration 2 => N.singleRoot W ν p b L x.1 x.2)
      (N.publicLaw.toMeasure.prod ν.toMeasure) :=
  Trim.plan_integrable
    (Grid.Net.valid_plan W (Grid.heights N.k N.D) hν N.hk (N.length_four b) hL)
    (Signal.rate_pos _) ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)) hL p

theorem clipCost_integrable (hν : IsFreeBoundaryState betaChi ν) (p : Part)
    (b : Bool) (hL : 1 ≤ L) :
    Integrable (N.clipCost W ν p b L) N.publicLaw.toMeasure :=
  ((N.singleRoot_integrable W hν p b (N.depth_one b)).sub
    (N.singleRoot_integrable W hν p b hL)).abs.integral_prod_left

theorem clipping_le (hν : IsFreeBoundaryState betaChi ν) (p : Part) (b : Bool) (hL : 1 ≤ L) :
    (∫ σ, |N.clipping W ν p b L σ| ∂ν.toMeasure) ≤
      N.intensity b * (2 * ∫ ω, N.clipCost W ν p b L ω ∂N.publicLaw.toMeasure) := by
  have hi := N.singleRoot_integrable W hν p b hL
  have hj := N.singleRoot_integrable W hν p b (N.depth_one b)
  have hd := Trim.center_average (ν := ν) (X := N.singleRoot W ν p b L)
    (Y := N.singleRoot W ν p b (N.depth b)) hi hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (N.intensity_pos b).le)
  rw [← integral_const_mul]
  refine le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only
  rw [← abs_of_pos (N.intensity_pos b),← abs_mul,mul_sub]
  rfl

theorem clipSmall (hν : IsFreeBoundaryState betaChi ν) (b : Bool) (hL : 1 ≤ L)
    (hs : ∀ p, (∫ ω, N.clipCost W ν p b L ω ∂N.publicLaw.toMeasure) ≤
      D * M ^ q * Real.exp (-(a * M))) :
    N.ClipSmall W ν b L a (2 * D) q M := by
  intro p
  refine (N.clipping_le W hν p b hL).trans ?_
  rw [mul_assoc (2 : ℝ),mul_assoc (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hs p) zero_le_two) (N.intensity_pos b).le

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
