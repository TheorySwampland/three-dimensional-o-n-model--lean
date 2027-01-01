module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Stopped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Axis

/-! At any fixed span one may move the starting point along the axis. Taking this limit first yields arbitrarily long spans without restricting the depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Smooth.Exterior
open Recovery.Smooth.Exterior.Ball (values)
open Translation (Tilt)
open Translation.Placement
open scoped Classical Topology

namespace Reading

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {S : LatticeFamily} {p : RealTest} {c : Spacing} {m L : ℕ} {Δ : ℝ}
    {u : Decoder Index A} {Y : Reader (Word A m)}
    {T : ℕ → Tilt (Word A m)} {s : ℕ → ℕ}
    {ε : ℕ → ℝ} {D : ℕ × ℕ → ℕ}

open Carrier (Reported)
open Carrier.Spin.Drive (Spans)
open Recovery.Layer.Band.Tree (grouped)
variable {ι : Type} {F : Filter ι} {κ η : ℝ} {r : Carrier.Tier.Route A (Word A m)}
    {O K : ι → ℕ} {w : ℕ → Letters A}
    {P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)}


open Selection.Letter.Packet.Field.Radial (System)
open Carrier.Spin.Signal (axis_countable axis_step)

omit [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem recurrent {l : Filter ℕ}
    (h : ∀ k : ℕ, Tendsto (fun n => n+k) l l) :
    Spans l ((atTop : Filter ℕ).curry l) Prod.snd Prod.fst := by
  intro p hp
  rw [eventually_curry_iff]
  refine .of_forall fun n => ?_
  change ∀ᶠ j in l, ∀ k ≤ 3*n+1, p (j+k)
  simp_rw [← Finset.mem_range_succ_iff]
  exact (eventually_all_finset _).mpr fun k _ => (h k).eventually hp

theorem recurring [(Chain.axis ν S p Q m L).NeBot]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) (sy : System Q Δ)
    (hr : ∀ᶠ i in Chain.axis ν S p Q m L, Reported ν (w i) (P i) κ η)
    (hs : ∀ᶠ i in Chain.axis ν S p Q m L,
      P (i+1) = Carrier.Tier.coarse (grouped (P i) m) r.kernel ∧ r.Valid (grouped (P i) m) η)
    (d : ∀ n, Outer (normalizedLaw Q) Y n (s n) (T n).zone)
    (q : Sequence (normalizedLaw Q) Y) (q' : FineFamily (normalizedLaw Q) u Δ m)
    (D : ℕ × ℕ → ℕ) (he : ∀ i, 0 < ε i) :
    ∃ (o k : ℕ → ℕ → ℕ) (x : ∀ j, Profile ν r κ η (D j)),
      Chosen ν S p Q L D x w P o k ∧
      ∀ n i, Trigger hν S m L Δ d q q' D ε n i (o n i+(D (n,i)+1)) := by
  let l := Chain.axis ν S p Q m L
  have : l.IsCountablyGenerated := axis_countable hν hS hp hm
  have : ((atTop : Filter ℕ).curry l).NeBot := by
    refine ⟨fun hv => ?_⟩
    have hh : ∀ᶠ _ in (atTop : Filter ℕ).curry l, False := by rw [hv]; trivial
    exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
  have hk : Tendsto Prod.fst ((atTop : Filter ℕ).curry l) atTop := by
    refine tendsto_iff_forall_eventually_mem.mpr fun U hU => eventually_curry_iff.mpr ?_
    exact (show ∀ᶠ n in atTop, n ∈ U from hU).mono fun n hn => .of_forall fun _ => hn
  exact stopped hν hS hp hQ hc hm sy.covariance (recurrent
    (axis_step (L := L) hν hS hp hQ sy hm)) hk hr hs d q q' D he

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
