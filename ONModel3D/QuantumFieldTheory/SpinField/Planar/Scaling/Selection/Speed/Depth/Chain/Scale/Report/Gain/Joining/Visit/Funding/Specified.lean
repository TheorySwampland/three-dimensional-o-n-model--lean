module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Ceiling

/-! Register the common physical sample against the two template constants and retain the actual kernel and exponent. -/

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
set_option maxHeartbeats 3000000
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

variable {t J V}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone} {γ : ℝ → Fin r → ℝ}
    {hμ : μ.val ≤ 1/10} {I : Type uΞ} {l₀ : Filter I} {z : I → ℝ}
    {L' p' d' u' : ℝ} {η' : Wide}
    [FiniteDimensional ℝ (low Q Δ p')]
    {t' : Grade.Template sp e q y r₀ r₁ L' β l c₀ d₀ price}
    {X' : Supply κ Q Δ p' d' u' η'}

open Shield.Frontier.Letter.Activation
open Shield.Frontier.Letter.Activation.Record
open Shield.Frontier.Letter.Activation.Record.Arc
open Spherical.Projection.Registration (Model)
open scoped Ring

local notation "S₀" => X.atWidth μ hμ
local notation "f₀" => x ∘ γ
local notation "y₀" => J.move ∘ (x ∘ γ)
local notation "D₁" => inverse (S₀) ∘ (y₀)
local notation "d₁" => V.exponent ∘ γ

variable {hg : Supply.Gap σ Q Δ d'} {k' : ℕ}
    {v' : I → Table.Map X'.F.Tone} {f' : I → Table.Map t'.frame.Tone}
    {P₀ : I → FieldLaw 2}


local notation "C₁" => (2 + max 1 ‖t.gain.sheet‖)
local notation "A₁" => (1 + ‖(LinearMap.toContinuousLinearMap
  (Mark.gram t.frame (Grade.law (normalizedKernel Q) Δ)))⁻¹ʳ‖)

theorem OnArc.specified_samples
    (h : OnArc.{uΞ} t J V g μ hμ x γ)
    (hends : t.frame.ends = t'.frame.ends) (hbook : t'.book = t.book)
    (hz : Tendsto z l₀ (𝓝[≠] 0)) (he : ∀ᶠ i in l₀, (fun j => g j (γ (z i))) = 0)
    (hM : ∀ᶠ i in l₀, Nonempty (Measured t' X' hg k' (v' i) (f' i) (P₀ i)
      (V.kernel (γ (z i))) (V.exponent (γ (z i))))) :
    ∀ᶠ i in l₀, ∃ p : Grade.Raw t.gain t.book μ C₁ A₁ Δ,
      ∃ T : High.Interpret.Stamp X'.h X'.m.a X'.o (v' i),
        Surface.Extension.Fits (f₀) (D₁) (d₁) (z i) p ∧
        p.K = V.kernel (γ (z i)) ∧ p.δ = V.exponent (γ (z i)) ∧
        T.b = t.book ∧ T.L = p.L ∧ T.D = p.D ∧ X'.Observed hg k' (v' i) T := by
  have hb := h.ceiling hz
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hr⟩ := h
  filter_upwards [hr I l₀ z hz he,hM,hb] with i hi hm hb
  obtain ⟨_,p,_,hδ,hx,hD,hK,_⟩ := hi
  obtain ⟨m⟩ := hm
  have h₁ : ∀ j k, |Mark.Book.entry p.D j k| ≤ A₁ := by
    rw [hD]
    exact hb.2
  have h₂ : max 1 ‖t.frame.put t.gain.sheet μ.width p.x‖ ≤ C₁ := by
    rw [hx]
    exact hb.1
  let p₀ : Grade.Raw t.gain t.book μ C₁ A₁ Δ :=
    ⟨p.K,p.δ,p.exchangeable,p.conformal,p.continuous,p.close,p.D,p.right,h₁,p.x,p.printed,h₂⟩
  obtain ⟨hL,hT⟩ := m.token.agree_weak p₀ hends hK hδ
  exact ⟨p₀,m.token.stamp,⟨hδ,hx,hD⟩,hK,hδ,m.token.book.trans hbook,hL,hT,m.observed⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
