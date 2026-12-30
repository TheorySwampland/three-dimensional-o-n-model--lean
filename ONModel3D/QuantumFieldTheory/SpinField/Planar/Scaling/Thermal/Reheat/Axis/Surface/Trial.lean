module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Path
import Mathlib.Tactic.Positivity

/-! The lower strip comparison uses finite physical probes only.
Their two packing inequalities pay for all flat rail steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Filter Real
open Equator.Loop.Time.Lower Equator.Loop.Time.Lower.Scale
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.FiniteArm (FiniteContact)
open PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {D : CutData K.system}
    {z Z h τ k α : ℝ}

/-- A comparison between the physical contact and the cost per unit
width of two long disjoint rectangles. -/
structure Balance (G : Ground H) (z : ℝ) : Prop where
  nonneg : 0 ≤ z
  contact : ContactBound G.vacuum (planeNet G.net) 1 z
  strip : (z : EReal) ≤ limsup
    (Equator.Window.Pulse.Line.rate (Rectangle.probes G.vacuum (planeNet G.net))) atTop

namespace Balance

variable [TopologicalSpace.SeparableSpace H] (b : Balance G z)

include b

theorem line {φ : ℝ → ℝ} (p : WindowData D) (r : RailSchedule G.net G.vacuum 1)
    (v : Vacuum G.vacuum) (h : Quote r v φ) :
    (ledger r v h).Line z := by
  obtain ⟨C,hC,he⟩ := p.exterior
  exact (Rectangle.physical_detector r v h p.planar p.rigid p.boosts hC he).line zero_lt_one
    (Rectangle.physical_copies v.unit v.finite p.planar p.rigid hC he) b.strip

theorem step (p : WindowData D) (R : RailMotion G.net G.vacuum 1) (ha : 0 < α)
    (hZ : 0 ≤ Z) (hb : ProbePrice G Z) (hf : FiniteContact G.net G.vacuum 1)
    (hg : ∀ w, GoodTube (planeNet G.net) 1 (duration h w)) (σ : Speed 1 h τ k) :
    AtStep G.vacuum G.net α z (Pressure.Budget.weight * Z) σ := by
  let v := vacuum p.unit
  let d := p.schedule v R
  have hq := p.fixed_quote v d hZ hb
  let u := R.frames K.system h τ k
  have ht := path_tests (S := K.system) p.unit G.locality p.planar p.rigid
    p.horizontal p.propagate σ
  have c : DiskSeam u 1 := seam D p.planar p.propagate p.horizontal p.annular p.cover
    (Pressure.Budget.reflection K) R σ (hg []) ht
  have hj := σ.gluing p.propagate p.cover u
  have hr : (spatialGain G.vacuum).Represents G.vacuum := spatialRepresents p.unit
  have hd : TubeDuality G.net σ := p.toPlatformData.tube_of_split d v hr p.annular p.cover σ R hg
  refine ⟨v,d,_,hq,u,c,R,?_,b.line p d v hq,hr,hj,hd,?_⟩
  · intro j
    simpa only [abs_zero,mul_zero,exp_zero,mul_one] using
      Equator.Loop.Time.Lower.Scale.growth (mul_nonneg Pressure.Budget.weight_pos.le hZ)
        ha (by positivity : 0 < 2*(2:ℝ)^j) 0
  · exact actual_stages D p.toPlatformData p.thin p.split p.cover v R d σ c hf hj hd hg
      (p.local_test v _)

end Balance
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
