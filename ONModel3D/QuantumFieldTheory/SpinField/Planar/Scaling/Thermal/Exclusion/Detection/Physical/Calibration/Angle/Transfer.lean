module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.GateLocal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! An angular event inside a square acts by the same indicator on
the Haar component, independently of the exterior vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row hit)
open Stiffness.Markov (level upper lower mirror reindex)
open Planar.Recovery.Plane.Sheet.Mirror (Gate)
open Thermal.Exclusion.Detection.Positive (square)
open Positive.Rank (bottom coord)
open scoped InnerProductSpace

variable {h : ℕ} {s t : Finset Bit} {x y : Row s}

open Positive.Rank (Patch)
open Thermal.Exclusion.Detection.Positive (prior)
open Positive.Disk (Exterior anchor extension extension_base attach)
open Positive.Disk.Gibbs (observed_cell restrict_cell)
open Positive.Cross.Plane (State)
open FixedCenter.Large.Projection (lift)
open scoped Topology
open ContinuousLinearMap (adjoint)

theorem restrict_attach (hh : 1 ≤ h) {E : Set (Positive.Config (Patch h))}
    (he : MeasurableSet E) (p : Positive.Test (Patch h)) :
    ∃ u : Positive.Square.Space h,
      (∀ U : Exterior h, Positive.Disk.Gibbs.restrict (observed_cell he) (attach U (lift p)) =
        attach U u) ∧ ⇑u =ᵐ[prior (Patch h)] E.indicator p := by
  let S : Positive.Disk.Split.Mask h := fun _ => False
  let b := Positive.Disk.Gibbs.Bin.splitEvent S he
  obtain ⟨f,hb,hv,hf⟩ := b.bridge 0
  let K := adjoint (extension hh).base.toContinuousLinearMap
  let u := K (b.operator 0 (attach (anchor h) (lift p)))
  have hk (w : Positive.Square.Space h) : K (attach (anchor h) w) = w := by
    rw [← extension_base hh]
    exact (extension hh).return_base _
  have hu : Tendsto (fun n => lift (f n * p)) atTop (𝓝 u) := by
    refine ((K.continuous.tendsto _).comp (b.gate_attach 0 hh hb hv (anchor h) p)).congr
      fun n => hk _
  refine ⟨u,fun U => ?_,?_⟩
  · rw [restrict_cell S he]
    exact tendsto_nhds_unique (b.gate_attach 0 hh hb hv U p)
      (((attach U).continuous.tendsto _).comp hu)
  obtain ⟨l,hl,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hq : b.cell 0 = E := by
    ext z
    simp [b,Positive.Disk.Gibbs.Bin.cell,Positive.Disk.Gibbs.Bin.splitEvent]
  have ht (n : ℕ) : ⇑(lift (f n * p)) =ᵐ[prior (Patch h)] ⇑(f n * p) :=
    ContinuousMap.coeFn_toLp _ _
  filter_upwards [hlim,hf,ae_all_iff.mpr ht] with w hw hv' ht'
  have ha := tendsto_nhds_unique hw (((hv'.comp hl.tendsto_atTop).mul_const (p w)).congr
    fun n => (ht' (l n)).symm)
  rw [ha,Positive.Disk.Gibbs.Bin.mark,hq]
  by_cases h' : w ∈ E <;> simp [h']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
