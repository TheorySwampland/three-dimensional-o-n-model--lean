module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.End.Last

/-! Complete the field limit using the long table at the chosen price and the cylinder table from its registered first chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter MeasureTheory Module Reference Letter Selection.Residue
open Eliminate (low Label averaged)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen fixedEigen_finite)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Flow.Mark (gram)
open Flow.Slot (table)
open Letter.Period.Magnetic.Print (scaled)
open Recovery.Letter
open UniqueCFT.Rigidity.Arc (scalar complexSeries QuotientRing)
open Selection.Path
open Radial.Magnetic.Word
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries
open scoped Topology

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

variable {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {sp : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal 44)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {v : Model Q Δ m (A × Tag.Bits)} (l : Layout hν S p sp e u) (z : Stationary v)
    {σ : ℝ} (W : Fields z.coordinates (Δ+2*σ))
    {η θ : Flow.Wide} {H : ℝ → ℝ} {β s₀ ℓ γ δ : ℝ}
    {x : ℕ → Modes v}


open Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (ReadsFirst)


variable [Nonempty κ] [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]
    [BorelSpace (A × Tag.Bits)]


theorem Layout.of_last {k : ℕ} (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hΔ : Δ < 1) (ha : Selection.Return.Local.Smooth.Available z.setup)
    (hs : Flow.Room.Spacious l.first.frame l.first.tuning l.first.frame.bound)
    (hc : W.seed.Cubic) (hk : 0 < k) (he : width m = (3^l.a)^k)
    {w : CutWidths l.a σ} (hr : ReadsFirst l z W w.outer)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hx : ∃ q : ℕ → Modes v, Tendsto q atTop (𝓝 0) ∧ q =ᶠ[Depth.visit ν S p Q s₀ ℓ] x)
    {J : ℕ → ℝ}
    (hJ : Common (Depth.visit ν S p Q s₀ ℓ)
      (Radial.Measured.cost x (Speed.cost H β s₀ ℓ) 1) J)
    (h : l.Last z W w H β s₀ ℓ x J) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  have hθ : 0 < w.inner.val := by rw [w.half]; exact mul_pos w.positive one_half_pos
  have late := l.late z W hS hp hQ hΔ ha hs hc hk he w.small hr hw hℓ hβ hH hv
    w.positive w.half w.strict w.wider w.positive w.budget hx hJ
  obtain ⟨j,hj,hj',d₀,hwall,hk'⟩ := (h.and_eventually late).exists
  obtain ⟨n,hn,hn'⟩ := ((hj hj' d₀ hwall).and_eventually hk').exists
  obtain ⟨T,hT,g,hu,hcost,hpr,hsp,hrec,B,Y,hB,hy,hY,h₂,hcomp⟩ := (hn.and_eventually hn').exists
  obtain ⟨⟨r,b,hb,hf⟩,c,L,hL⟩ := l.registered z W g hS hp hQ hΔ ha hs hc hk he w.small hr
    w.positive w.half w.strict hθ hsp hpr hB hY h₂
  obtain ⟨z₀,hz⟩ := hrec w.outer.val w.outer.nonneg
  refine g.complete_axis l z hS hp hℓ hcomp hz ?_
  intro Z hZ hbase hforce
  exact ⟨r,b,hb,hf,hT g hu hcost hpr hsp hrec B Y hB hy hY h₂ r b hb hf c L hL z₀ hz
    Z hZ hbase hforce⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
