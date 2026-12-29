module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Growth
import Mathlib.Tactic.Linarith

/-! # Running the historical estimate at a varying radius

Only the independent logarithmic estimate on the half-disk budget is
used to construct its future majorant. A band modulus bounds the arms
by a constant plus an arbitrarily small multiple of that majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Reverse.Bootstrap
open Loop.Variation
open Window.Pulse.Tube (Box)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {b K c d C G κ r e : ℝ} {v f : ℝ → ℝ}

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem Modulus.arms (h : Modulus (entropy ν) C v) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 < C) (hv : ∀ r > (0:ℝ), 0 ≤ v r) (hm : MonotoneOn v (Ioi 0)) :
    Absorbed (entropy ν) v :=
  Loop.Reverse.Bootstrap.one hν hC one_pos hv hm
    (fun r hr => h r (zero_lt_one.trans_le hr))

theorem budget_info (hs : StripEntropy S b) (he : ExteriorDecay S) (hk : 0 ≤ K)
    (hh : Step.HalfBound S K) :
    FiniteWeight (Wedge.budget S) ∧
      (∀ r > (0:ℝ), 0 ≤ future (Wedge.budget S) r) ∧
      MonotoneOn (future (Wedge.budget S)) (Ioi 0) := by
  obtain ⟨A,hA,ha⟩ := Wedge.growth hs he hk hh
  have hf := FiniteWeight.of_log hA ha
  exact ⟨hf,fun r hr => (Wedge.budget_nonneg hs he hk hh r).trans (hf.le hr),
    hf.mono (Wedge.budget_mono hs he hk hh)⟩

theorem arms_of_modulus (hν : IsFreeBoundaryState betaChi ν)
    (h : ∃ C > (0:ℝ), Modulus (entropy ν) C (future (Wedge.budget (entropy ν)))) :
    Absorbed (entropy ν) (future (Wedge.budget (entropy ν))) := by
  obtain ⟨he,_,⟨_,hk,hh⟩,_⟩ := inputs hν
  obtain ⟨_,hv,hm⟩ := budget_info (Plane.strip hν) he hk hh
  obtain ⟨_,hC,hb⟩ := h
  exact hb.arms hν hC hv hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope
end
