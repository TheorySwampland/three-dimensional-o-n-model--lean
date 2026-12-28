module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Force
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import ONModel3D.StatisticalMechanics.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Translate

/-! Translation invariance puts every centered difference of a spin
correlation on the test packet. The sensor itself need only be square
integrable and measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Difference (delta step)
open QFTInfra.LatticeMaximalCorrelation renaming translate → relocate
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open StatisticalMechanics (continuous_shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}

def read (ν : ProbabilityMeasure (SpinConfiguration 2)) (X Y : Observable) (y : Site) :=
  ∫ σ, move y X σ * Y σ ∂ν.toMeasure

def size (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) :=
  Real.sqrt (∫ σ, X σ ^ 2 ∂ν.toMeasure)

def difference (i : Fin 3) (Y : Observable) :=
  move (-step i) Y - move (step i) Y

theorem continuous_move (hY : Continuous Y) (u : Site) : Continuous (move u Y) :=
  hY.comp (continuous_shift _)

theorem continuous_difference (hY : Continuous Y) (i : Fin 3) :
    Continuous (difference i Y) :=
  (continuous_move hY _).sub (continuous_move hY _)

theorem shift_read (hν : IsFreeBoundaryState betaChi ν)
    (hX : Measurable X) (hY : Continuous Y) (y u : Site) :
    read ν X Y (y + u) = read ν X (move (-u) Y) y := by
  have hr := (Threshold.reflected hν).1
  have hm : Measurable (fun σ => move (y + u) X σ * Y σ) :=
    (hX.comp (hr.stationary _).measurable).mul hY.measurable
  rw [read, ← Construction.Transfer.invariant (hr.stationary (-u)) hm]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have he : relocate (y + u) (relocate (-u) σ) = relocate y σ := by
    funext t
    simp only [relocate]
    congr 1
    abel
  change X (relocate (y + u) (relocate (-u) σ)) * Y (relocate (-u) σ) =
    X (relocate y σ) * Y (relocate (-u) σ)
  rw [he]

theorem integrable (hν : IsFreeBoundaryState betaChi ν)
    (hx : MemLp X 2 ν.toMeasure) (hY : Continuous Y) (y : Site) :
    Integrable (fun σ => move y X σ * Y σ) ν.toMeasure :=
  (hx.comp_measurePreserving ((Threshold.reflected hν).1.stationary y)).integrable_mul
    (show MemLp Y 2 ν.toMeasure from hY.memLp_of_hasCompactSupport (.of_compactSpace _))

theorem delta_read (hν : IsFreeBoundaryState betaChi ν)
    (hX : Measurable X) (hx : MemLp X 2 ν.toMeasure) (hY : Continuous Y)
    (i : Fin 3) (y : Site) :
    delta i (read ν X Y) y = read ν X (difference i Y) y := by
  rw [delta, shift_read hν hX hY, sub_eq_add_neg y, shift_read hν hX hY, neg_neg]
  simp only [read, difference, Pi.sub_apply, mul_sub]
  rw [integral_sub (integrable hν hx (continuous_move hY _) y)
    (integrable hν hx (continuous_move hY _) y)]

theorem read_bound (hν : IsFreeBoundaryState betaChi ν)
    (hX : Measurable X) (hx : MemLp X 2 ν.toMeasure) (hY : Continuous Y) (y : Site) :
    |read ν X Y y| ≤ size ν X * size ν Y := by
  have hu := (Threshold.reflected hν).1.stationary y
  have hi : Integrable (fun σ => move y X σ ^ 2) ν.toMeasure :=
    (hx.comp_measurePreserving hu).integrable_sq
  have hj : Integrable (fun σ => Y σ ^ 2) ν.toMeasure :=
    (hY.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : (∫ σ, move y X σ ^ 2 ∂ν.toMeasure) = ∫ σ, X σ ^ 2 ∂ν.toMeasure :=
    Construction.Transfer.invariant hu (show Measurable (fun σ => X σ ^ 2) from hX.pow_const _)
  refine (OrderedPhase.Wick.abs_integral_mul_le_sqrt hi hj).trans_eq ?_
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
