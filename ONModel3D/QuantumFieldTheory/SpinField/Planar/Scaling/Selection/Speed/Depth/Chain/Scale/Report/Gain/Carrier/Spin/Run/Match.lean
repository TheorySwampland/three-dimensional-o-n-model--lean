module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Trend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Symmetry

/-! Identify all low columns at moving starting points.
The centered cubic symmetry and every finite moment survive the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

open Filter Finset MeasureTheory Reference
open Selection.Meet.Reading (Hilbert)
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (power)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Sweep (History positions position_fst position_bound positions_neBot)
open Contact (Words Follows)
open Critical
open Selection.Letter.Packet.Field (Model)
open scoped Topology
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m : ℕ} {ν : ProbabilityMeasure Ω} {U : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {q : ℕ → Letters A}

def Available (Y : Measurement I ν U β q) (l : Filter ℕ) : Prop :=
  ∀ {ι : Type} {F : Filter ι} {a K : ι → ℕ}, Drive.Spans l F a K →
    ∀ᶠ s in F, Active Y (a s) (3*K s+1)

structure Matched (Y : Measurement I ν U β q) (l : Filter ℕ) (v : Letters A)
    (M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ) (U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v) : Prop where
  words : Words l q v
  matrix : ∀ {ι : Type} {F : Filter ι} {a i : ι → ℕ}, Tendsto (fun s => a s+i s) F l →
    ∀ x : I, ∀ t, Tendsto (fun s => kernelAt m (fun j => width (Y.ℓ (a s+j)))
      (fun j => Y.low (a s+j)) (fun j => Y.coef (a s+j)) (i s) (Pi.single x 1) t)
      F (𝓝 (M₀ t (Pi.single x 1)))
  low : ∀ {ι : Type} {F : Filter ι} [F.NeBot] {i : ι → ℕ}, Tendsto i F l →
    ∀ {p : ι → Letters A}, Words F p v →
    ∀ {V : ∀ s, Hilbert (p s)} (h : ∀ s S z, 0 < entries (p s) S z)
      {d D : ℝ}, 0 < d → (∀ᶠ s in F, Decays (p s) 2 d D (canon (h s) (V s))) →
    ∀ x : I, (∀ᶠ s in F, Reads (reader (Y.P (i s+1))) ν (V s)
      (spread (grid (width (Y.ℓ (i s))) m) (Y.low (i s) (Pi.single x 1))) fun _ _ => 0) →
    Follows F p v V (U₀ (Pi.single x 1))

variable {ι : Type} {F : Filter ι} {a K : ι → ℕ} {l : Filter ℕ}
    {Y : Measurement I ν U β q} {E : ∀ s, Entry I q (a s)}
    {v : Letters A} {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v}
    {h : ∀ s j S z, 0 < entries (chain q (a s) j) S z}

structure Sequence (Y : Measurement I ν U β q) (l : Filter ℕ) (F : Filter ι)
    (a K : ι → ℕ) (E : ∀ s, Entry I q (a s)) : Prop where
  growing : Tendsto K F atTop
  span : Drive.Spans l F a K
  moments : Moments Y
  active : ∀ᶠ s in F, Active Y (a s) (3*K s+1)
  recorded : ∀ᶠ s in F, Recorded Y (3*K s+1) (E s)

theorem Sequence.room (r : Sequence Y l F a K E) (t : ℕ) :
    ∀ᶠ z : ι × ℕ in positions F K, z.2+t < 3*K z.1+1 := by
  filter_upwards [position_bound,position_fst.eventually (r.growing.eventually (eventually_ge_atTop t))]
    with z hz ht
  omega

theorem Sequence.words (r : Sequence Y l F a K E) (w : Matched Y l v M₀ U₀) (t : ℕ) :
    Words (positions F K) (fun z => chain q (a z.1) (z.2+t)) v := by
  intro S y
  exact (w.words S y).comp (r.span.slide r.growing (t+1))

def Entry.column {a : ℕ} (e : Entry I q a) (i : ℕ) :
    (I → ℝ) →ₗ[ℝ] Hilbert (chain q a i) := e.Λ (i+1)

theorem Sequence.low (r : Sequence Y l F a K E)
    (h : ∀ s j S z, 0 < entries (chain q (a s) j) S z)
    (t : ℕ) (x : I) (k : ℕ) (hk : 0 < k) :
    ∃ d > (0:ℝ), ∃ D : ℝ, ∀ᶠ z : ι × ℕ in positions F K, Decays (chain q (a z.1) (z.2+t)) (2*k) d D
      (canon (h z.1 (z.2+t)) ((E z.1).column (z.2+t) (Pi.single x 1))) := by
  obtain ⟨d,hd,D,_,_,_,_,_,_,_,hm⟩ := r.moments k hk
  refine ⟨d,hd,D,?_⟩
  filter_upwards [position_fst.eventually r.active,position_fst.eventually r.recorded,r.room t]
    with z ha he ht
  exact (hm ha he (h z.1)).1 _ ht x

theorem Sequence.reads (r : Sequence Y l F a K E) (t : ℕ) (x : I) :
    ∀ᶠ z : ι × ℕ in positions F K,
      let i := a z.1+(z.2+t)
      Reads (reader (Y.P (i+1))) ν ((E z.1).column (z.2+t) (Pi.single x 1))
        (spread (grid (width (Y.ℓ i)) m) (Y.low i (Pi.single x 1))) fun _ _ => 0 := by
  filter_upwards [position_fst.eventually r.recorded,r.room t] with z he ht
  exact he.reads _ ht _

variable [F.NeBot]

theorem Sequence.follows (r : Sequence Y l F a K E) (w : Matched Y l v M₀ U₀)
    (h : ∀ s j S z, 0 < entries (chain q (a s) j) S z) (t : ℕ) (x : I) :
    Follows (positions F K) (fun z => chain q (a z.1) (z.2+t)) v
      (fun z => (E z.1).column (z.2+t) (Pi.single x 1)) (U₀ (Pi.single x 1)) := by
  have : (positions F K).NeBot := positions_neBot
  obtain ⟨d,hd,D,hD⟩ := r.low h t x 1 one_pos
  exact w.low (p := fun z : ι × ℕ => chain q (a z.1) (z.2+t)) (r.span.slide r.growing t) (r.words w t)
    (V := fun z => (E z.1).column (z.2+t) (Pi.single x 1)) (fun z => h z.1 (z.2+t)) hd hD x (r.reads t x)

theorem Sequence.symmetric {Q : FieldLaw 2} {Δ : ℝ} (v : Model Q Δ m A)
    {Y : Measurement I ν v.K v.U.letter q} (r : Sequence Y l F a K E)
    {L : (I → ℝ) →ₗ[ℝ] Hilbert v.q} (w : Matched Y l v.q M₀ L)
    (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ s j S z, 0 < entries (chain q (a s) j) S z) (x : I) :
    L (Pi.single x 1) ∈ Signal.symmetricSubspace v := by
  have : (positions F K).NeBot := positions_neBot
  refine Signal.limit_symmetric v hν (l := positions F K)
    (p := fun z : ι × ℕ => chain q (a z.1) (z.2+0))
    (V := fun z : ι × ℕ => (E z.1).column (z.2+0) (Pi.single x 1))
    (fun z => h z.1 (z.2+0)) (r.words w 0)
    (r.follows w h 0 x) (r.low h 0 x) ?_
  filter_upwards [r.reads 0 x,position_fst.eventually r.active] with z hread hact
  obtain ⟨_,_,g,_⟩ := hact
  exact ⟨_,_,hread,Signal.spread_even hν (Y.even _ _) (width_pos _) _,g.covariant (z.2+0+1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run
