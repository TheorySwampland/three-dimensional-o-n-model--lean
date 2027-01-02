module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Restart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Price

/-! The reports used by both views of the same visit. The record may
change width after the stationary law has been fixed. Its source, time
cutoff and calibrated response do not change. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration.Reading

open Filter Asymptotics MeasureTheory NonGaussian Critical Reference Meet
open Recovery.Letter
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Network.Flow (Wide)
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth)
open Selection.Layer (restartDisplacement)
open Critical.Interaction (Kernel)
open Magnetic.Word
open Magnetic.Word.Geometry (Ready)
open Magnetic.Word.Contact (stationaryPoint marks)
open scoped Topology Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {Q : FieldLaw 2} {Δ : ℝ} {m n : ℕ} {V : Model Q Δ m (A × Tag.Bits)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {d : ℝ} {hd : 0 < d}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {s : Stationary V}
    {l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters (A × Tag.Bits)}
    {r : Route (A × Tag.Bits) (Recovery.Letter.Word (A × Tag.Bits) m)}
    {f : ℕ → Update.Layers (A × Tag.Bits)}
    {C : Calibration hν ε δ M s l w Z hd r f}

variable [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes V → H} {sensor : Modes V → Reader (A × Tag.Bits)} {src : Modes V → Source}
    {c₀ : Letter.Pattern (A × Tag.Bits) → ℝ}
    {Y : (Fin s.rank → ℝ) → Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}
    {Φ : Reference.Family V.K s.coordinates.detector φ sensor src
      (Magnetic.Trace.table s.setup.orthonormalBasis.toBasis c₀ Y)}
    {htab : Magnetic.Trace.TableData s.coordinates.drift (MvPowerSeries.subst s.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates s.setup.dynamics.Q) c₀ Y}
    (a : C.Reading J n Φ htab)
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Network.Flow.Frame κ} {c : Book κ}
    {g : ℕ} {R : ℕ → F.Tone → ℝ} {W : (Fin s.rank → ℝ) → Network.Table.Map F.Tone}
    {γ τ : Wide} {k : Modes V → Kernel 2} {e : Modes V → ℝ}
    {α H₀ M₀ η C₀ C₁ C₂ C₃ C₄ K c' B L μ B' L' μ' : ℝ}

local notation "D" => s.coordinates.detector
local notation "b" => s.setup.orthonormalBasis.toBasis
local notation "X" => Modes V
local notation "p" => Profile.sample (Survey.sample V g 4) (C.words J a.R)
local notation "graph" => Short.read c.unit c.base c.left c.right p
local notation "P" => Meet.Weight.threshold w J'
local notation "N" => Meet.Weight.actual w J'
local notation "T" => Meet.Weight.actual w J
local notation "Y₀" => fun j => Survey.shell m g (Survey.thickness 4 j)
local notation "y₀" => Seed.mark V

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 6144 in
set_option synthInstance.maxSize 1024 in
theorem dual [l.NeBot]
    (hm : 1 ≤ m) (hJ : Common l w J') (hn : Magnetic.Word.Trace.Narrow l N T)
    (hnext : (fun i => w (i+1)) =O[l] w)
    (hF : F.period = (width m:ℝ)) (hτ : c.unit.val ≤ 1)
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hr : Magnetic.Word.Geometry.Margin η c.inner c.outer) (hg : 0 < g) (hη : 16 ≤ (g:ℝ)*η)
    (hG : Growth ν α H₀) (hM : 0 ≤ M₀)
    (hs : Contact.Sources ν V.K g y₀ V.U.letter (layers Z) l F c P N η C₁ M₀)
    (he : Contact.Expenses V.K Y₀ y₀ (layers Z) (C.words J a.R) l F c P N η C₂)
    (hQ : Contact.Endpoints V.K Y₀ y₀ (layers Z) l F c P N R η C₃ B L μ)
    (hb : 1 ≤ B) (hL : 0 ≤ L) (hc : 0 < μ)
    (ho : Contact.Ordinary l F c P N p R η C₀ K c')
    (hsrc : Magnetic.Word.Trace.Source l T V.K (layers Z) (C.words J a.R))
    (ht : Magnetic.Word.Trace.Target l T V.K (fun i => layers Z (i+1)))
    (hN : Contact.Endpoints V.K Y₀ y₀ (fun i => layers Z (i+1)) l F c P N
      (fun i => R (i+1)) η C₄ B' L' μ')
    (hb' : 1 ≤ B') (hL' : 0 ≤ L') (hc' : 0 < μ')
    (hfixed : ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ i, ‖x i‖ ≤ Φ.radius ∧ φ (x i) = 0) →
      Magnetic.Word.Trace.Target l T V.K (fun i _ => Φ.letter (x i)))
    (hrestore : ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ i, ‖x i‖ ≤ Φ.radius ∧ φ (x i) = 0) →
      ∃ C ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∃ L ≥ (0:ℝ), ∃ c₁ > (0:ℝ),
        ∀ᶠ i in l, ∀ t : F.Tone, F.size t ≤ P i →
          ∀ j ∈ Finset.Icc (Meet.Weight.start C (F.size t)) (N i), ∀ v, Ready η t j v →
            let V' := Survey.panel V.K (Y₀ j) y₀ (marks c t j v)
            let Q' := Meet.Mixing.mean (Φ.letter (x i)) V'.sites
            V'.Positive Q' ∧ V'.Priced Q' (stationaryPoint (k (x i)) (e (x i)) c t v) j B L c₁ (Real.exp (B * F.size t)))
    (hpoint : ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ i, ‖x i‖ ≤ Φ.radius ∧ φ (x i) = 0) →
      ∀ᶠ i in l, ∀ β ≥ γ.val, ∀ t : F.Tone, ∃ u : Contact.Realization c t,
        u.point = stationaryPoint (k (x i)) (e (x i)) c t ∧
        F.widen γ.val β (W ((b).equivFunL (x i))) t = (Magnetic.Word.Layer.load F β t)⁻¹ * u.value) :
    ∀ β : Wide, γ.val < β.val → β.val ≤ τ.val →
      ∀ z : ℕ → Network.Table.Map F.Tone, Magnetic.Word.Layer.Records l F β.val P R z →
      (let y := restartDisplacement D (layers Z)
       Contact.Reports l y (scale y w n) F c.base β.val c.inner c.outer graph (fun i => z (i+1))) ∧
      ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ᶠ i in l, φ (x i) = 0) →
      let y := fun i => (D).read (Φ.letter (x i)) - (D).read (layers Z i 0)
      Contact.Reports l y (scale y w n) F c.base β.val c.inner c.outer graph
        ((F.widen γ.val β.val ∘ W ∘ (b).equivFunL) ∘ x) := by
  intro β hβ _ z hz
  constructor
  · exact a.restart_reports (F := F) (c := c) (g := g) (J' := J')
      hm hJ hn hnext hF hτ hA hB hr hg hη hG hM hs he hQ hb hL hc ho hsrc ht
      hN hb' hL' hc' β.val z hz
  intro x hx hx₀
  refine a.reports (F := F) («p» := graph) (c₁ := c.inner) (d₁ := c.outer) (Δ' := c.base)
    (β := β.val) (Y := F.widen γ.val β.val ∘ W ∘ (b).equivFunL) ?_ x hx hx₀
  intro u hu hv q y hlink hvar
  obtain ⟨E,_,B,hB',L,hL',μ,hμ,hm'⟩ := hrestore u hu hv
  exact Linked.frozen_graph (V := V) («b» := c) (F := F) («D» := s.coordinates.detector)
    (U := C.words J a.R) (q := layers Z) (n := n) (g := g) (w := w) (J := J') (β := β.val)
    (z := fun i => Φ.letter (u i)) (G := fun i => k (u i)) (e := fun i => e (u i))
    (Z := (F.widen γ.val β.val ∘ W ∘ (b).equivFunL) ∘ u) (C₄ := E)
    hm hJ hn hF hτ hA hB hr hg hη a.profile_base hG hM hs he hQ hb hL hc
    ho hsrc hlink (hfixed u hu hv) hvar hB' hL' hμ hm'
    ((hpoint u hu hv).mono fun _ h => h β.val hβ.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration.Reading
