module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.End.Windows

/-! The measured reading and the comparison use the route of the assembled trial at the offset chosen for renewal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Chain.Scale.Report.Gain.Joining.Passage (Sampling)
open Critical Filter NonGaussian Reference Stress
open Letter.Packet.Field
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Restart (joint)
open Chain.Scale.Report (layers Track)
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Joining.Experiment (Assembled Visits)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Radial.Magnetic.Actual.Bridge (TracedAdmits RowsAt)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ} {c : Spacing} {ψ : RealTest}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d ξ θ δ τ η γ t : ℝ} {g : ↥(box n) → RealTest}
    {ρ : Group3 →* Equiv.Perm A} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {v : Model Q Δ m (A × Tag.Bits)} {H : ℝ → ℝ} {β : ℝ}

variable [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]
    [BorelSpace (A × Tag.Bits)]


open Network.Eliminate (low)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector)
open Selection.Letter.Period.Magnetic.Short.Free (Fields)
open Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (ReadsFirst)
open NonGaussian

set_option maxHeartbeats 3600000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable {κ ι : Type} [Fintype κ] [Fintype ι] [Nonempty κ]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)]
    {hν : IsFreeBoundaryState betaChi ν} {sp : Network.Flow.Spectrum Q Δ}
    {E : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal 44)}
    {σ η' : ℝ}
    (L₁ : Layout hν S p sp E u) (s : Stationary v) (W : Fields s.coordinates (Δ+2*σ))
    (ω : CutWidths L₁.a σ) (route : Route (A × Tag.Bits) (Word (A × Tag.Bits) m))


theorem Layout.of_windows {k : ℕ} (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hΔ : Δ < 1) (ha : Selection.Return.Local.Smooth.Available s.setup)
    (hs : Network.Flow.Room.Spacious L₁.first.frame L₁.first.tuning L₁.first.frame.bound)
    (hc : W.seed.Cubic) (hk : 0 < k) (he : width m = (3^L₁.a)^k)
    (hread : ReadsFirst L₁ s W ω.outer) (hj : (joint hν S p Q c).NeBot)
    (hu : Lookup.Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D m)
    {B C χ : ℝ} (hD : Lookup.Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B C χ D)
    (hv : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v)
    (had : TracedAdmits ν ε η') (hr : Assembled hν S p c v (Meet.Restart.Tagged.reader h ψ ξ)
      (Lookup.letters hν S h ψ ξ g m ((width m:ℝ)^Δ) t D) s.coordinates.detector ε η' route)
    (hw₀ : L₁.Windows s W ω route c h ψ ξ g t D η') :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  have hθ : 0 < ω.inner.val := by rw [ω.half]; exact mul_pos ω.positive one_half_pos
  obtain ⟨L,H,β,hH,hβ,hβ',hv',hwin⟩ := hw₀ (fun _ _ =>
    L₁.admits s W hS hp hQ hΔ ha hs hc hk he ω.small hread hθ ω.strict)
  have hm : 1 ≤ m := (show 1 ≤ 2 by decide).trans hu.wide
  obtain ⟨b₀,hb₀,_,hvs⟩ := hr.visits L
  obtain ⟨hn,ha',G,hG,hb,hx,hs',hr',⟨L₀,⟨T⟩⟩,F,b,hp',hle,ht,hf,hJ⟩ :=
    concurrent_axis hν hS hp hQ hj hH hβ hβ' hv' hu hD hv s L hb₀ (hr.aligned L)
  obtain ⟨visit⟩ := hvs hp' hle
  obtain ⟨M,hrows⟩ := hwin (Report.Gain.Carrier.Spin.Signal.axis_countable hν hS hp hm)
    hn ha' G hG hb hx hs' hr' F b hp' ht visit hf hJ
  obtain ⟨J₀,_,ha₀,_,hlip⟩ := hJ 1 hβ'
  obtain ⟨J,hJ',hl⟩ := hrows (Radial.Magnetic.Actual.Bridge.rows_at M s hν hS hp hQ T
    had ht hf ha₀ hlip v.omitted hm)
  exact L₁.of_last s W hS hp hw hQ hΔ ha hs hc hk he hread (Chain.log_width hm)
    hβ hG hb hx hJ' hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
