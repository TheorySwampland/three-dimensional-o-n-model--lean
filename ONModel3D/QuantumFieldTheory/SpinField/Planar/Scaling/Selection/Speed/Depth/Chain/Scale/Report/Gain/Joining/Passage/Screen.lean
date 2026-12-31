module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Sieve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Transit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Group

/-! Follow the ladder of adjacent reports. The ordinary annuli
suffice for disclosure prefixes. At the final link only, allow the
inner radius to reach two thirds of the outer radius, as required
by the calibration estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology Classical

open Carrier.Tier (Route)
open Meet.Reading (positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Balance (Schedule Screened)

variable {F A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {m : ℕ} {d D κ : ℝ}

section

def Approximated (d D : ℝ) : ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F]
    [MeasurableSingletonClass F], Route A F → Letters F → Prop
  | _, _, _, _, _, @Route.last _ _ _ _ _ _ _ K, p =>
    ∀ z q, Trace.Link K p z q → Shield.Attained z d D
  | _, _, _, _, _, @Route.next _ _ _ _ _ _ _ _ _ _ _ _ K r, p =>
    ∀ z q, Trace.Link K p z q → Shield.Approximation z d D ∧ Approximated d D r q

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem Approximated.across {r : Route A F} {p : Letters F}
    (h : Approximated d D r p) (hp : Trace.Strict p) :
    Shield.Across d D r p := by
  induction r with
  | last K =>
    intro z q hz
    exact Shield.Annulus.wall (Shield.Attained.annulus (h z q hz) (hz.strict hp))
  | next K r ih =>
    intro z q hz
    obtain ⟨hu,hv⟩ := h z q hz
    exact ⟨hu.wall (hz.strict hp),ih hv (hz.next_strict hp)⟩

theorem annuli (hd : 0 < d) (hD : 0 < D) :
    ∃ C > (0:ℝ), ∀ {F A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
      [MeasurableSingletonClass A] [Fintype F] [Nonempty F] [MeasurableSpace F]
      [MeasurableSingletonClass F] {r : Route A F} {p : Letters F} {q : Letters A},
      Approximated d D r p → Trace.Strict p → Trace.Strict q →
      entries q = Trace.outputTable p r.kernel → Annular q (d/2) C := by
  obtain ⟨C,hC,ha⟩ := annular hd hD
  refine ⟨C,hC,?_⟩
  intro F A _ _ _ _ _ _ _ _ r p q h hp hq he
  induction r with
  | last K =>
    have hz : Trace.Link K p (Trace.pairLaw K p) q := ⟨(Trace.linked K p).both,he⟩
    intro m n N hm hn hN
    exact ha hz hq (Shield.Attained.annulus (h _ _ hz) (hz.strict hp)) hm hn hN
  | next K r ih =>
    have hz := Trace.linked K p
    intro m n N hm hn hN
    exact ih (h _ _ hz).2 (hz.next_strict hp) (he.trans (Trace.compose_table K p hz r.kernel).symm) hm hn hN

end

/-! The stationary output is read on the very same grouped law
used to screen each history. All constants precede the choice of
the stationary letter law. -/

section

def covers (r : Route A (Word A m)) (q : Letters A) (d D : ℝ) : Prop :=
  ∀ p, Trace.Packed q p → Approximated d D r p

theorem screened {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    {r : Route A (Word A m)} (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hd : 0 < d) (hD : 0 < D) (hκ : 0 < κ) :
    ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ q : Letters A,
      Homogeneous q → Lower q κ → K.push q = q → covers r q d D →
      Trace.Shielded r q c B ∧ (∀ (hp : Trace.Strict q) (μ : Schedule), Screened μ r q hp c B) ∧
      Annular q (d/2) C := by
  obtain ⟨c,hc',B,hB,ht⟩ := Shield.transfer r hd hD hκ
  obtain ⟨C,hC,ha⟩ := annuli hd hD
  refine ⟨c,hc',B,hB,C,hC,?_⟩
  intro q hh hl hs h
  have hq : Trace.Strict q := positive hl hκ
  obtain ⟨hw,hg⟩ := ht q hh hl (fun p hp => (h p hp).across (hp.strict hq))
  have hv := Trace.Fixed.of_push hc hr hs hh hl hw
  have hx := Trace.cells_pack q m
  exact ⟨hw,hg,ha (h _ hx) (hx.strict hq) hq (hv.fixed _ hx)⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
