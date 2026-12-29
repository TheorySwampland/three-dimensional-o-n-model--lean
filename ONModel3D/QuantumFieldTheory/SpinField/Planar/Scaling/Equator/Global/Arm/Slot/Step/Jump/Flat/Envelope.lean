module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A square-root bound for thin bands in the critical plane

First include the right-angle force in a finite dyadic envelope.
The band estimate then controls the arm history. Reopening the angle
with a sufficiently narrow slit removes the extra force. Only the
half-disk budget remains in the final arm bound. -/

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

theorem preliminary (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hf : Inner.FlipInvariant S) (hk : 0 ≤ K) (hh : Step.HalfBound S K)
    (hex : ExteriorMonotone S) (hG : 0 ≤ G)
    (hgap : ∀ r > (0:ℝ), r * stripGap S r ≤ G)
    (hfin : FiniteWeight f) (hm : MonotoneOn f (Ioi 0))
    (hL : ∀ r > (0:ℝ), 0 ≤ f r) (hv : ∀ r > (0:ℝ), Wedge.budget S r ≤ f r)
    (hF : ∀ r > (0:ℝ), ∀ H > 0, r * (stripGap S r + Force.F S r H (r/4)) ≤ f r) :
    ∃ A > (0:ℝ), Modulus S A (future f) := by
  obtain ⟨C,hC,hctl⟩ := Scale.Fee.power hs he hk hh hfin hm hL hv hF
  refine weighted hs he hk hh hex hf hG hgap hfin hm hL hv
    (show 0 ≤ 1000*C by positivity) ?_
  intro A ha H hH k hκ ε hε
  filter_upwards [Scale.Price.eventually hs hf he hk hh ha hH hκ (hctl A ha) hε] with T hT
  exact hT.trans_eq (by ring)

theorem modulus (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), Modulus (entropy ν) C (future (Wedge.budget (entropy ν))) := by
  obtain ⟨he,hf,⟨K,hk,hh⟩,G,hG,hgap⟩ := inputs hν
  obtain ⟨_,_,hc,hd,hS⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have h := Plane.box hν
  have hrough := rough hs he hf hk hh h hc hS hG hgap
  obtain ⟨hfin,hm,hL,hv,hF⟩ := overview hs he hk hh hrough
  obtain ⟨C,hC,hb⟩ := preliminary hs he hf hk hh h.exterior hG hgap hfin hm hL hv hF
  have ha := hb.arms hν hC (fun r hr => (hL r hr).trans (hfin.le hr)) (hfin.mono hm)
  exact close hs he hf hk hh h hc hd hS hG hgap hrough hfin hm hL hC hb ha

theorem thin (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ r > (0:ℝ), ∀ e > (0:ℝ), e ≤ r/1000 →
      one (entropy ν) (6*r/5) (4*r) r e ≤
        C * (1 + (peak (entropy ν) (8*r/5) +
          future (Wedge.budget (entropy ν)) (8*r/5))) * √(e/r) :=
  modulus hν

theorem plane (hν : IsFreeBoundaryState betaChi ν) :
    Absorbed (entropy ν) (future (Wedge.budget (entropy ν))) :=
  arms_of_modulus hν (modulus hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope
end
