module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Packet

/-! Pair the physical expansion against any continuous spectator.
The spatial translation acts only on the root insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress Stress.Fixed Stress.Fixed.Construction MeasureTheory
open Mesh Response
open Response.Root (Scale)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

variable {ν : Grid.Law} {X Y Z : Observable} {n k : ℕ} {h A C : ℝ} {B : Potential}

theorem integrable_test (hν : IsFreeBoundaryState betaChi ν)
    (hi : Integrable X ν.toMeasure) (a : Site) (hY : Continuous Y) :
    Integrable (fun σ => move a X σ * Y σ) ν.toMeasure := by
  obtain ⟨D,hd⟩ := isCompact_univ.exists_bound_of_continuousOn hY.continuousOn
  exact (((Threshold.reflected hν).1.stationary a).integrable_comp_of_integrable hi).mul_bdd
    hY.aestronglyMeasurable (c := D) (.of_forall fun σ => hd σ (Set.mem_univ _))

theorem pairing_add (hν : IsFreeBoundaryState betaChi ν)
    (hi : Integrable X ν.toMeasure) (hj : Integrable Z ν.toMeasure)
    (a : Site) (hY : Continuous Y) :
    pairing ν (X + Z) a Y = pairing ν X a Y + pairing ν Z a Y := by
  unfold pairing
  rw [← integral_add (integrable_test hν hi a hY) (integrable_test hν hj a hY)]
  exact integral_congr_ae (.of_forall fun σ => add_mul _ _ _)

theorem linear_memLp (s : Scale n A h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) (B : Potential) (x : Site) :
    MemLp (linearArray ν W H k A B h n x) 2 ν.toMeasure := by
  have hn := s.positive
  have hh := s.spacing
  have hl := (Grid.Net.valid_plan W H hν hk s.length s.depth).local_bound hν (Signal.rate_pos _)
    ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)) s.depth
    (by positivity : 0 < (k:ℝ)^3) (by positivity : 0 < (n:ℝ)*h)
  unfold linearArray contraction
  apply memLp_finsetSum
  intro i _
  apply memLp_finsetSum
  intro j _
  exact ((hl.state i j).1.const_mul ((n:ℝ)^3)).const_mul _

theorem full_pairing (s : Scale n A h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hv : Flux.Regular (Flux.field (velocity B)) C) (a : Site) (hY : Continuous Y) :
    pairing ν (full ν W H k n h (depth A h) B a) a Y -
      pairing ν (linearArray ν W H k A B h n a) a Y =
    pairing ν (correctionArray ν W H k A B Flux.quadratic h n a) a Y +
      pairing ν (correctionArray ν W H k A B Flux.remainder h n a) a Y := by
  have hi := (linear_memLp s hν W H hk B a).integrable (by norm_num)
  have hj := (quadratic s hν W H hk hv a).1.box.memLp.integrable (by norm_num)
  have hl := (remainder s hν W H hk hv a).1.box.memLp.integrable (by norm_num)
  rw [full_expansion s hν W H hk hv a,pairing_add hν (hi.add hj) hl a hY,
    pairing_add hν hi hj a hY]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
