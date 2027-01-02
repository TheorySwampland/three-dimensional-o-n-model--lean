module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Restore

/-! Use a single extension for the full spherical table and its germ after every allowed pullback to the same local real chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

universe uΞ

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open scoped Classical Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

open Critical.Interaction (OrthogonalLaw Kernel)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Print (scaled)
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Equator.Rigid (normalizedLaw normalizedKernel)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Precision.Seed.Bare.Rooted (ChartPrint FieldChart FieldPrint)
open QFTInfra.Foundation Stress

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v₀ : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v₀ r}
    {a : StationaryCoordinates v₀.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v₀.estimates s.dynamics.Q) v₀.q s.dynamics.F}
    {α : ℝ} {W : Fields a α} {σ : ℝ} {k : ℕ}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀)
    {τ : Type} {g : τ → (Fin r → ℝ) → ℝ}


open Spherical.Moment (Signed)

open Shield.Frontier.Letter.Activation
open Shield.Frontier.Letter.Activation.Record
open Shield.Frontier.Letter.Activation.Record.Arc
open Spherical.Projection.Registration (Model)
open scoped Ring

variable {x : (Fin r → ℝ) → Table.Map t.frame.Tone} {γ : ℝ → Fin r → ℝ}
    {hμ : μ.val ≤ 1/10} {ρ : ℝ} {M : Model t.frame}
    {I : Type uΞ} {l₀ : Filter I} {z : I → ℝ}

local notation "S₀" => X.atWidth μ hμ
local notation "f₀" => x ∘ γ
local notation "y₀" => J.move ∘ (x ∘ γ)
local notation "D₁" => inverse (S₀) ∘ (y₀)
local notation "d₁" => V.exponent ∘ γ

variable {t J V}
variable [l₀.NeBot] {n : ℕ}

theorem OnArc.pullback
    (h : OnArc.{uΞ} t J V g μ hμ x γ)
    (hz : Tendsto z l₀ (𝓝[≠] 0)) (he : ∀ᶠ i in l₀, (fun j => g j (γ (z i))) = 0)
    (E : Surface.Extension.Input t.gain μ (f₀) (D₁) (d₁) Δ ρ) :
    Restores E (S₀).h X.m.a X.o t.book (y₀) := by
  obtain ⟨C,_,A₀,_,hf⟩ := h.fits hz he
  have h₀ : (y₀) 0 = X.F.slice X.o μ.width := h.2.2.1
  have hy : AnalyticAt ℝ (y₀) 0 := h.2.2.2.1
  intro m n I Z b θ q sites j hroom hd v hv hθ R hR hT
  exact restores E t.result.valid.fit h₀ hy hz hf hroom hd v hv hθ hR hT

open Equator.Rigid (normalizedKernel)

theorem OnArc.tables
    (h : OnArc.{uΞ} t J V g μ hμ x γ)
    (hz : Tendsto z l₀ (𝓝[≠] 0)) (he : ∀ᶠ i in l₀, (fun j => g j (γ (z i))) = 0)
    (E : Surface.Extension.Input t.gain μ (f₀) (D₁) (d₁) Δ ρ)
    (hc : Surface.Extension.Admissible t.gain t.book μ (t.frame.slice t.gain.sheet μ.width)
      (LinearMap.toContinuousLinearMap (Mark.gram t.frame (Grade.law (normalizedKernel Q) Δ)))⁻¹ʳ Δ M)
    (hn : 0 < n) (hm : M.radius*(1/(n:ℝ)) ≤ 1) (I₀ Z : Type) :
    ∃ T : Wide → ℝ → Table.Map (Surface.State I₀ Z M n), (∀ a, AnalyticAt ℝ (T a) 0) ∧
      (∀ a, M.loss ≤ a.val → Surface.Reads a (T a) 0 (fun _ => 1) (E.raw t.book M)) ∧
      (∀ z₀ : ℝ, |z₀| < ρ/2 → ∀ a : Wide, M.loss ≤ a.val → ∀ y,
        Surface.charge a y * T a z₀ y = Surface.Extension.read z₀ (E.value t.book M y.2.val)) ∧
      ∀ (a : Wide), M.loss ≤ a.val → ∀ {θ : Wide}, μ.val ≤ θ.val →
      ∀ {q₀ : ℝ} {sites : Finset Site} {j₀ : ℕ}
        (hr : Route.Trace.Chart.Room M X.F u q₀ sites n (Slot.scale t.frame j₀))
        (hb : Route.Trace.Chart.Budget M X.F n (Slot.scale t.frame j₀) a θ X.m.a)
        (s₀ : Spherical.Atlas.Space) (hs : ‖s₀‖ = 1),
      ∀ᶠ z₀ in 𝓝 (0:ℝ), hr.pull (I := I₀) (Z := Z) hb s₀ hs (T a z₀) =
        Arc.unmarked (G := X.F) (u := u) X.h.fit.one (X.h.upper.le.trans (half_le_self zero_le_one))
          q₀ sites I₀ Z μ X.o (y₀) θ z₀ := by
  obtain ⟨C,_,A₀,_,hf⟩ := h.fits hz he
  have hc' : Surface.Extension.Admissible t.gain t.book μ ((f₀) 0) ((D₁) 0) Δ M := by
    change Surface.Extension.Admissible t.gain t.book μ ((f₀) 0) (inverse (S₀) ((y₀) 0)) Δ M
    rw [h.2.2.1,h.1,zero_inverse t J hμ]
    exact hc
  have hf' : ∀ᶠ i in l₀, ∃ p : Grade.Raw t.gain t.book μ C A₀ Δ,
      Surface.Extension.Fits (f₀) (D₁) (d₁) (z i) p := by
    filter_upwards [hf] with i hi'
    obtain ⟨p,_,hp,_⟩ := hi'
    exact ⟨p,hp⟩
  obtain ⟨T,hT,hR,hr⟩ := E.raw_family (b := t.book) (m := M) t.result.valid.fit t.book_ends hz hf' hc' hn hm I₀ Z
  refine Exists.intro T (And.intro hT (And.intro hR (And.intro hr ?_)))
  intro a ha θ hw q₀ sites j₀ hroom hb s₀ hs
  exact h.pullback hz he E hroom hb s₀ hs hw (hT a) (hR a ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
