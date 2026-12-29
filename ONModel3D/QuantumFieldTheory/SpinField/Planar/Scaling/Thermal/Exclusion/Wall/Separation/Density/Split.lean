module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall

/-! A signed Borel reading supported strictly inside a cube may
first be conditioned at that cube. Its two continuous nonnegative
parts each cost at most the original prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open MeasureTheory StatisticalMechanics
open scoped Classical
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed (gibbsAverage continuous_gibbsAverage prediction IsBoundedObservable)
open Stress.Fixed.Construction (freeCube prediction_wall wall_dependsOn integral_wall_mul)
open Stiffness.Markov (upper)
open QFTInfra.LatticeMaximalCorrelation renaming translate → shiftConfig

variable {r d : ℕ} {X W : Reading}

def layer (r : ℕ) (X : Reading) : Wall.Observable :=
  if hc : Continuous (gibbsAverage (box (r-1)) X) then ⟨_,hc⟩ else 0

def part (r : ℕ) (X : Reading) (b : Bool) : Wall.Observable :=
  if b then ⟨_,(layer r X).continuous.sup (continuous_const (y := 0))⟩
  else ⟨_,(layer r X).continuous.neg.sup (continuous_const (y := 0))⟩

theorem layer_eq (hX : IsBoundedObservable X) (hx : DependsOn X (box (r-1) : Set Site)) :
    ⇑(layer r X) = gibbsAverage (box (r-1)) X := by
  simp only [layer,dite_eq_left (continuous_gibbsAverage hX hx)]
  rfl

theorem part_nonneg (r : ℕ) (X : Reading) (b : Bool) (σ : Spin) : 0 ≤ part r X b σ := by
  cases b <;> exact le_max_right _ _

theorem part_cost (hr : 0 < r) (hX : IsBoundedObservable X)
    (hx : DependsOn X (box (r-1) : Set Site)) (b : Bool) :
    DependsOn (part r X b) (box r : Set Site) ∧
      prediction (part r X b) r ≤ prediction X r := by
  have hl : DependsOn (layer r X) (box r : Set Site) := by
    rw [layer_eq hX hx]
    exact (wall_dependsOn hr hX.1 (hx.mono (Finset.coe_subset.mpr
      (Critical.Cut.box_subset (Nat.sub_le _ _))))).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  constructor
  · intro σ τ he
    cases b
    · exact congrArg (fun u : ℝ => max (-u) 0) (hl he)
    exact congrArg (fun u : ℝ => max u 0) (hl he)
  rw [Delete.Source.prediction_eq hr (part_nonneg r X b),prediction_wall hX.1,← layer_eq hX hx]
  refine integral_mono ((part r X b).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((layer r X).continuous.abs.integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_
  cases b
  · exact max_le (neg_le_abs _) (abs_nonneg _)
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem behind_translate (X : Reading) (d : ℕ) (σ : Spin) :
    behind d X σ = X (shiftConfig (-(Pi.single 2 (d:ℤ) : Site)) σ) := rfl

theorem part_pair (hr : 0 < r) (hd : r ≤ d) (hX : IsBoundedObservable X)
    (hx : DependsOn X (box (r-1) : Set Site)) (hW : IsBoundedObservable W)
    (hw : DependsOn W (upper 2 0)) :
    (∫ σ, behind d X σ * W σ ∂vacuum) =
      (∫ σ, behind d (part r X true) σ * W σ ∂vacuum) -
      ∫ σ, behind d (part r X false) σ * W σ ∂vacuum := by
  let x := -(Pi.single 2 (d:ℤ) : Site)
  have he : DependsOn W {u | u - x ∉ box (r-1)} := by
    apply hw.mono
    intro u hu hm
    have ha := ((PhaseDiagram.Pressure.box_mem_iff _ _).mp hm 2).2
    simp [x] at ha
    change 0 ≤ u 2 at hu
    omega
  have hi (b : Bool) : Integrable (fun σ => behind d (part r X b) σ * W σ) vacuum :=
    ((behind_bounded (.of_continuous (part r X b).continuous) _).mul hW).integrable
      Detection.Positive.Transfer.law
  rw [← integral_sub (hi _) (hi _)]
  refine (integral_wall_mul free_at_chi x hX hW he).trans ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change gibbsAverage (box (r-1)) X (shiftConfig x σ) * W σ =
    max (layer r X (shiftConfig x σ)) 0 * W σ - max (-layer r X (shiftConfig x σ)) 0 * W σ
  rw [← layer_eq hX hx,← sub_mul]
  exact congrArg (· * W σ) (posPart_sub_negPart _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
end
