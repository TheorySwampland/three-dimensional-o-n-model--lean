module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Kernel

/-! Moving starts determine the limiting renewal kernel and
all its stationary columns, with summable bounds at every order. -/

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

variable {ι : Type} {F : Filter ι} {a K : ι → ℕ} {l : Filter ℕ}
    {Y : Measurement I ν U β q} {E : ∀ s, Entry I q (a s)}
    {v : Letters A} {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v}
    {h : ∀ s j S z, 0 < entries (chain q (a s) j) S z}

open Signal (stationaryKernel ColumnBounds)

theorem Sequence.matrix (r : Sequence Y l F a K E) (w : Matched Y l v M₀ U₀) (t : ℕ) (x : I) :
    Tendsto (fun z : ι × ℕ => (E z.1).history.M z.2 (z.2+t+1) (Pi.single x 1))
      (positions F K) (𝓝 (M₀ t (Pi.single x 1))) := by
  have hz := w.matrix (a := fun z : ι × ℕ => a z.1) (i := Prod.snd)
    (r.span.slide r.growing 0) x t
  refine hz.congr' ?_
  filter_upwards [position_fst.eventually r.recorded,r.room 0] with z he ht
  exact (he.kernel z.2 ht x t).symm

theorem Sequence.columns (r : Sequence Y l F a K E)
    (h : ∀ s j S z, 0 < entries (chain q (a s) j) S z) (k : ℕ) (hk : 0 < k) :
    ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∃ ρ ∈ Set.Ioo (0:ℝ) 1,
    ∀ t x, ∀ᶠ z : ι × ℕ in positions F K,
      Decays (chain q (a z.1) (z.2+t+1)) (2*k) d (D*ρ^t)
        (canon (h z.1 (z.2+t+1)) ((E z.1).history.L z.2 (z.2+t+1) (Pi.single x 1))) := by
  obtain ⟨_,_,_,_,d,hd,D,hD,ρ,hρ,hm⟩ := r.moments k hk
  refine ⟨d,hd,D,hD,ρ,hρ,?_⟩
  intro t x
  filter_upwards [position_fst.eventually r.active,position_fst.eventually r.recorded,r.room t]
    with z ha he ht
  exact (hm ha he (h z.1)).2 _ _ ht x

variable [F.NeBot]

theorem Sequence.trends (r : Sequence Y l F a K E) (w : Matched Y l v M₀ U₀)
    (h : ∀ s j S z, 0 < entries (chain q (a s) j) S z)
    (hh : ∀ s j, Homogeneous (chain q (a s) j))
    (hfix : U.push v = v) (hv : Homogeneous v) (h₀ : ∀ S x, 0 < entries v S x) :
    Sweep.Trends F K (fun s => (E s).history) M₀ (stationaryKernel (advance hv h₀ hfix) U₀ M₀) := by
  have : (positions F K).NeBot := positions_neBot
  refine ⟨r.growing,fun t => Recursion.tendsto_of_columns (r.matrix w t),r.words w,?_⟩
  obtain ⟨d,hd,D,hD,ρ,hρ,hf⟩ := r.columns h 1 one_pos
  refine Signal.follows_chain (p := fun z : ι × ℕ => chain q (a z.1)) (i := Prod.snd)
    (U := fun z => (E z.1).column) (L := fun z => (E z.1).history.L)
    (M := fun z => (E z.1).history.M) (n := fun z => 3*K z.1+1)
    (fun z => hh z.1) hv (fun z => h z.1) h₀ hfix (k := 1) (D := D)
    le_rfl hd (r.words w) (r.follows w h) (r.matrix w) ?_ r.room ?_
  · intro t x
    exact (hf t x).mono fun _ h => h.mono le_rfl le_rfl
      (mul_le_of_le_one_right hD.le (pow_le_one₀ hρ.1.le hρ.2.le))
  filter_upwards [position_fst.eventually r.recorded] with z he
  obtain ⟨_,_,hs,Z,hx⟩ := he.expansion
  exact ⟨hs,Z,(E z.1).history.b,(E z.1).history.W,hx⟩

theorem Sequence.stationary (r : Sequence Y l F a K E)
    {L₀ : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert v} (u : Sweep.Trends F K (fun s => (E s).history) M₀ L₀)
    (h : ∀ s j S z, 0 < entries (chain q (a s) j) S z)
    (h₀ : ∀ S x, 0 < entries v S x) : ColumnBounds h₀ L₀ := by
  have : (positions F K).NeBot := positions_neBot
  intro k hk
  obtain ⟨d,hd,D,_,ρ,hρ,hf⟩ := r.columns h k hk
  refine ⟨d,hd,fun n => D*ρ^n,(summable_geometric_of_lt_one hρ.1.le hρ.2).mul_left _,?_⟩
  intro n x
  exact Contact.canon_limit (l := positions F K)
    (p := fun z : ι × ℕ => chain q (a z.1) (z.2+n+1))
    (V := fun z : ι × ℕ => (E z.1).history.L z.2 (z.2+n+1) (Pi.single x 1))
    (W := L₀ n (Pi.single x 1)) (k := 2*k) (d := d) (D := D*ρ^n)
    (fun z => h z.1 (z.2+n+1)) h₀ (u.words (n+1)) (u.follows n x)
    (Nat.mul_pos two_pos hk) (hf n x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run
