module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Region

/-! Resample each translate in its own interior before applying an exterior difference estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Physical

open Finset MeasureTheory NonGaussian Critical Stress.Fixed
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing (jump)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Chain.Scale.Report.Gain.Joining.Translation (jump_exterior)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}
    {r s b j L : ℕ} {u v : Site}

theorem jump_bounded (hx : IsBoundedObservable X) (u : Site) (b : ℕ) :
    IsBoundedObservable (jump u b X) := by
  induction b with
  | zero => exact hx
  | succ b ih => exact (ih.translate u).sub ih

theorem exchange (hν : IsFreeBoundaryState betaChi ν)
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y)
    (hd : DependsOn Y (box (L-1) : Set Site)ᶜ) (hv : v ∈ box j) (hl : j+r < L) :
    ∫ σ, gibbsAverage (box r) X (StatisticalMechanics.shift v σ) * Y σ ∂ν.toMeasure =
      ∫ σ, X (StatisticalMechanics.shift v σ) * Y σ ∂ν.toMeasure := by
  change (∫ σ, (gibbsAverage (box r) X ∘ StatisticalMechanics.shift v) σ * Y σ ∂ν.toMeasure) = _
  rw [gibbsAverage_shift hx.1]
  apply integral_gibbsAverage_mul (free_isGibbs hν) (hx.translate v) hy
  intro σ η
  refine hd fun x he => ?_
  have hm : x ∉ StatisticalMechanics.move v (box r) := fun h => he (move_inside hv (by omega : j+r ≤ L-1) h)
  simp only [fillRegion,dite_eq_right hm]

theorem exchange_jump (hν : IsFreeBoundaryState betaChi ν)
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y)
    (hd : DependsOn Y (box (L-1) : Set Site)ᶜ) (hu : u ∈ box s)
    (hv : v ∈ box j) (hl : j+b*s+r < L) :
    ∫ σ, jump u b (gibbsAverage (box r) X) (StatisticalMechanics.shift v σ) * Y σ ∂ν.toMeasure =
      ∫ σ, jump u b X (StatisticalMechanics.shift v σ) * Y σ ∂ν.toMeasure := by
  induction b generalizing j v with
  | zero => exact exchange hν hx hy hd hv (by simpa using hl)
  | succ b ih =>
    have hi {Z : Observable} (hz : IsBoundedObservable Z) (t : Site) :
        Integrable (fun σ => jump u b Z (StatisticalMechanics.shift t σ) * Y σ) ν.toMeasure :=
      (((jump_bounded hz u b).translate t).mul hy).integrable ν
    have he (σ : SpinConfiguration 2) : StatisticalMechanics.shift u (StatisticalMechanics.shift v σ) = StatisticalMechanics.shift (v+u) σ := by
      funext i
      simp only [StatisticalMechanics.shift,add_assoc]
    rw [Nat.succ_mul] at hl
    simp only [jump,Pi.sub_apply,Function.comp_apply,he,sub_mul]
    rw [integral_sub (hi (hx.gibbsAverage _) _) (hi (hx.gibbsAverage _) _),
      integral_sub (hi hx _) (hi hx _),ih (add_inside hv hu le_rfl) (by omega),
      ih hv (by omega)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Physical
end
