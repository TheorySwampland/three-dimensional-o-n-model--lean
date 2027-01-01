module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.PricedLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.All

/-! All fixed earlier cutoffs use exactly the same charts and raw visits as
the terminal law. These are the comparisons required by the short window. -/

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
    {u : Decoder Index A} {W : Reader A}
    {T : ℕ → Tilt (Word A m)} {s : ℕ → ℕ}
    {q : Sequence (normalizedLaw Q) (groupedReader W Δ m)} {q' : FineFamily (normalizedLaw Q) u Δ m}
    {ε : ℕ → ℝ} {D : ℕ × ℕ → ℕ}

open Carrier (Reported)
open Carrier.Spin.Drive (Spans)
open Recovery.Layer.Band.Tree (grouped)
variable {ι : Type} {F : Filter ι} {κ η : ℝ} {r : Carrier.Tier.Route A (Word A m)}
    {O K : ι → ℕ} {w : ℕ → Letters A}
    {P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)}

open UniqueCFT.Report (Law)
variable {o k : ℕ → ℕ → ℕ} {J : Finset Index} {a : Decoder Index A}
    {τ δ B : ℝ} {x : ∀ j, Profile ν r κ η (D j)}
    (d : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (s n) (T n).zone)
    (hd : ∀ n k i, Pixels.Placed m k L i (fun z hz hu => (d n z hz hu).image) J)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Uses a J)

variable (σ : SpinConfiguration 2) (h : ∀ n, (T n).Disk δ B) (ht : |τ| < δ)
local notation "u₀" => (picked (plates d hd hν hS ha D o Δ) σ P h ht)
local notation "j₀" => (fun n i => o n i+(D (n,i)+1))

open Translation.Placement (tests bundle channel view)
open Carrier.Spin.Joint (Accompanies)
variable (hx : Chosen ν S p Q L D x w P o k)
    (hstop : ∀ n i, Trigger hν S m L Δ d q q' D ε n i (o n i+(D (n,i)+1)))
    (hg : Accompanies hν S p Q m L W P)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) (hΔ : Stress.ConformalLaw Q Δ)
    (hs : Tendsto s atTop atTop)
    (hD : ∀ᶠ n in atTop, Tendsto (fun i => D (n,i)) atTop atTop)
    (he : Tendsto ε atTop (𝓝 0))

include hx hstop hg hp hQ hc hm hΔ hs hD he

theorem full_limit (hG : 0 < Uniqueness.Rank.Radial.Wall.Read.gain Q)
    (hu : ∀ ω, u.law (values tests ω) = W.law ω)
    (hq : ∀ j y l, (q' j y).p l = view Δ m (j+2) y ((channel Δ r.kernel)^[l] a)) :
    ∀ᶠ n in atTop, ∀ j : ℕ, InnerLimit ν Q (fun i => u₀ (n,i)) r.kernel
      (finer Δ m (j+2) (d n) u) (Pixels.rawSites m ((T n).zone ∪ box (s n)) j) j := by
  have hv := hx.visits h ht (plates d hd hν hS ha D o Δ) σ hs
  filter_upwards [hv.all_inner hg hS hp hQ hc hm hΔ hD,hD] with n hn hn'
  have hj : Tendsto (fun i => o n i+(D (n,i)+1)) atTop (Chain.axis ν S p Q m L) := by
    refine Profile.stop_tendsto (u := fun i => u₀ (n,i)) (b := fun _ => 0)
      (hx.spans n) (.of_forall ?_)
    intro i
    change 0+D (n,i)+1 ≤ 3*k n i+1
    have := hx.room n i
    omega
  intro j
  refine hn j _ _ (fun z hz => finer_inside (d n) hz hu) ?_
  refine external_all hν hS hp hQ hc hm hΔ hG hj (d n) q' hq hn' he ?_ ?_ j
  · exact .of_forall fun i z hz hn =>
      agrees (D := D) (o := o) d hd hν hS ha σ P h ht r.kernel n i z hz hn
  exact .of_forall fun i => (hstop n i).2

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
