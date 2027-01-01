module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Implementation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coupling

/-! Run the chart selection with a prescribed accuracy sequence and retain its same underlying realization for the reflected density estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Smooth.Exterior.Ball (values)
open Translation (Tilt)
open Translation.Placement
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field (rebase)
open Selection.Letter.Packet.Field.Radial (System)
open Carrier.Spin.Joint (Accompanies)
open scoped Classical Topology

namespace Reading

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {S : LatticeFamily} {p : RealTest} {c : Spacing} {m L : ℕ} {Δ : ℝ}
    {T : ℕ → Tilt (Word A m)} {s : ℕ → ℕ} {D : ℕ × ℕ → ℕ}
    {β : Group3 →* Equiv.Perm A} {V W : Reader A} {K : Channel (width m) A}
    {κ η τ δ B : ℝ} {r : Carrier.Tier.Route A (Word A m)}
    {w : ℕ → Letters A} {P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)}
    (d : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (s n) (T n).zone)
    (σ : SpinConfiguration 2) (h : ∀ n, (T n).Disk δ B) (ht : |τ| < δ)
local notation "F₀" => (atTop.curry atTop : Filter (ℕ × ℕ))

open Recovery.Layer.Band.Tree (grouped)
open Spherical.Atlas (Resolution)
variable {ε : ℕ → ℝ} {R : Resolution} {f : ℕ → Spacing} {I : ∀ n, Site → Fin (R.count n)}

set_option maxHeartbeats 2400000 in
theorem joint_panel [(Chain.axis ν S p Q m L).NeBot]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) (sy : System Q Δ)
    (hr : ∀ᶠ i in Chain.axis ν S p Q m L, Carrier.Reported ν (w i) (P i) κ η)
    (hs : ∀ᶠ i in Chain.axis ν S p Q m L,
      P (i+1) = Carrier.Tier.coarse (grouped (P i) m) r.kernel ∧ r.Valid (grouped (P i) m) η)
    (hg : Accompanies hν S p Q m L W P)
    (hturn : ∀ i, Carrier.Spin.Covariant β (Carrier.reader (P i)))
    (b : Probes Q c Δ β K V W) (hb : r.kernel = Meet.Terminal.rule b.rule 0)
    (hs₀ : Tendsto s atTop atTop)
    (hD : ∀ᶠ n in atTop, Tendsto (fun i => D (n,i)) atTop atTop)
    (hpl : Translation.Placement (normalizedLaw Q) (groupedReader W Δ m)
      (fun n => install (d n)) T)
    (hl : ∀ n, Exchange.Locations R (f n) Δ (I n) (d n))
    (hw : ∀ g, ∀ᶠ n in atTop, Exchange.PricedCells (T n) τ β (s n) n R (I n) g) :
    ∃ (a : ℕ × ℕ → Pixels A) (x : ∀ j, Profile ν r κ η (D j)),
      Panel ν L β r κ η d b.final σ h ht D a x ∧
      Coupling hν S p Q L Δ (Pixels.samples a σ h ht s D) x (fun n => install (d n))
        (fun n => (T n).zone ∪ box (s n)) := by
  let ε := fun i : ℕ => 1/((i:ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨J,hJ⟩ := b.fixed.uses
  obtain ⟨o,k,x,hx,hstop⟩ := recurring hν hS hp hQ hc hm sy hr hs d b.coarse b.fine D
    (show ∀ i, 0 < ε i from fun i => by unfold ε; positivity)
  let hd := fun n k i => Exchange.Locations.placed (d n) (hl n) m k L i J
  let q := plates d hd hν hS hJ D o Δ
  have hv := hx.visits h ht q σ hs₀
  obtain ⟨hprior,hfull⟩ := priced_limit d hd hν hS hJ σ h ht hx hstop hg hp hQ hc hm
    sy.covariance hs₀ hD he hpl (by rw [hb]; exact b.word)
  refine ⟨fun j => (q j).graft (P (o j.1 j.2)) σ,x,
    ⟨hx.boxes h ht q σ hs₀ hD,hv.on_axis,hprior,hfull,?_,?_⟩,?_⟩
  · exact full_limit d hd hν hS hJ σ h ht hx hstop hg hp hQ hc hm sy.covariance hs₀ hD he
      sy.positive b.last (by rw [hb]; exact b.pixel)
  · exact rotations (D := D) (o := o) d hd hν hS hJ σ h ht r.kernel hs₀ b.start b.turn
      (fun n => .of_forall fun i => hturn (o n i)) hl hw
  refine hv.coupling (T := T) hg hS hp hQ hc hm sy.covariance
    (.of_forall fun n z hz => Translation.Placement.central (d n) hz) ?_
  filter_upwards [hD] with n hn
  intro X _ ρ _ π G hG
  have hh : ∀ l, b.coarse.p l = bundle Δ m ((channel Δ r.kernel)^[l] b.initial) := by
    rw [hb]
    exact b.word
  exact Translation.Placement.outside (S := S) (L := L)
    (a := fun i => picked q σ P h ht (n,i)) (j := fun i => o n i + (D (n,i)+1))
    hν sy.covariance (d n) hh (tendsto_atTop_mono (fun i => Nat.le_succ _) hn) he
    (.of_forall fun i z hz hx =>
      ⟨assigned (D := D) (o := o) d hd hν hS hJ σ P h ht r.kernel n i z hz hx,
        (hstop n i).1 z hz hx⟩) hG

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
