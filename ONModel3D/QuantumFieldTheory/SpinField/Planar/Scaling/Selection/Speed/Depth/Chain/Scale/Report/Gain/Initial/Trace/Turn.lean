module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Average

/-! The signed color half turn acts simultaneously on the physical spins and on stationary words. One accepted channel update gives the required physical witness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Stress.Fixed.Construction.Mesh.Root
open Block (width region)
open Recovery.Layer.Band.Tree (grouped child child_mem combine)
open Carrier (Reported reader)
open Carrier.Spin (Covariant carryWord)
open Recovery.Letter.Restart.Symmetry (Group3 site digit)
open Equator.Window.Ramp.Budget.Trial.Relay (turn turn_rotate)
open StatisticalMechanics.PhaseDiagram

/-- The spatial identity with both color signs reversed. -/
def half : Group3 := (1,⟨1,fun _ => true⟩)

private theorem turn_half (σ : Ω) : Carrier.Spin.turn half σ = turn (-1) σ := by
  have hcolor : Carrier.Spin.color half.2 = XY.spinMul (-1) := by
    refine LinearIsometryEquiv.ext fun x => ?_
    have he : Carrier.Spin.color half.2 x = -x := by
      refine PiLp.ext fun j => (Carrier.Spin.color_apply half.2 x j).trans ?_
      change (-1:ℝ)*x j = -x j
      rw [neg_one_mul]
    rw [he]
    apply XY.complexCoord.injective
    rw [map_neg]
    change -XY.complexCoord x = XY.complexCoord
      (XY.complexCoord.symm (((-1:Circle):ℂ)*XY.complexCoord x))
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp
  rw [Carrier.Spin.turn,hcolor,show half.1 = 1 from rfl,inv_one,map_one,turn_rotate]
  rfl

variable {A : Type} [Fintype A] {β : Group3 →* Equiv.Perm A}
    {m L : ℕ} {P : Sensor A 0 L}

theorem flips_covariant (h : Covariant β (reader P)) : Flips P (β half) := by
  intro σ i a
  have he := h half σ i a
  rw [turn_half,show half.1 = 1 from rfl,map_one] at he
  exact he

variable [MeasurableSpace A] [MeasurableSingletonClass A] {p q : Letters A}

theorem inversion_symmetric (h : Carrier.Tier.Symmetric β p) : Inversion (β half) p := by
  intro N y
  have he : carryWord β half N y = (fun i => β half (y i)) := by
    funext i
    change β half (y ((digit half.1 N).symm i)) = _
    refine congrArg (fun j => β half (y j)) ((digit half.1 N).injective ?_)
    rw [Equiv.apply_symm_apply]
    refine Subtype.ext ?_
    change i.val = site half.1 i.val
    rw [show half.1 = 1 from rfl,map_one]
    rfl
  rw [← he]
  exact h.mass half N y

variable [Nonempty A] {r : Route A (Word A m)} {K : Channel (width m) A}
    {ν : ProbabilityMeasure Ω} {η κ : ℝ}

theorem Witness.of_rule (hK : Meet.Mixing.Interior K) (hr : r.kernel = Meet.Terminal.rule hK 0)
    (h : Reported ν p P κ η) (hc : Covariant β (reader P))
    (hv : r.Valid (grouped P m) η) (hq : K.push p = q) :
    Witness ν r η κ (β half) p q := by
  refine ⟨L,P,h,flips_covariant hc,hv,?_⟩
  have hx : Packed p (signalLaw ν (grouped P m)) := by
    rw [← h.draw]
    exact fun _ _ => grouped_entries ν P _
  refine entries_injective ?_
  funext S y
  rw [(signal_link ν (grouped P m) r.kernel).output,hr,outputTable,
    ← hx.sum (fun w => ∏ i, (Meet.Terminal.rule hK 0 (w i)).mass (y i)),
    ← Meet.Bulk.cylinder p (fun v => ∏ i, (Meet.Terminal.rule hK 0 (pack m S v i)).mass (y i))]
  exact (K.entries_push p S y).symm.trans (congrArg (fun z => entries z S y) hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
