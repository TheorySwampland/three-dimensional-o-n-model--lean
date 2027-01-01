module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Unit

/-! Recover all finite input measurements against one original physical table and its actual vacuum on a common real neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open Network Network.Flow Network.Flow.Mark
open Scaling.Selection.Letter.Period.Magnetic.Print (change)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {η : Wide} {Y : ℝ → Table.Map F.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ : ℝ}

open Spherical Spherical.Mixed Spherical.Mixed.Terminal
open Scaling.Selection.Letter.Period.Magnetic.Print (Aligned)
open Critical (Spacing)

variable {b : Book κ} {C A : ℝ} {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}
    {v w : Atlas.Space}

local notation "S" => Grade.Sample t b η C A Δ

open Spherical.Mixed.Pocket
open Spherical.Mixed.Magnetic (base mark mark_pos slope height scalar_le bound bound_one width)

local notation "K₀" => width F b
local notation "H₀" => bound F Δ
local notation "A₀" => mark t η
local notation "C₀" => base t η
local notation "P₀" => height (sheetBound t η (Y 0)) η
local notation "D₀" => slope F η

open Spherical.Projection.Registration (Model)

local notation "M₀" => allowance b (bound F Δ * base t η) (matrixBound (D 0))

variable {m : Model F}

variable {I Z : Type} {n : ℕ} {a : Wide}

open Route.Trace.Chart (Room Budget localFactor)
open Calibration.High.Interpret (Stamp)

variable {G : Frame κ} {g : G.Tables} {μ θ : Wide} {u₀ q c γ : ℝ}
    {hr : Slot.Room G u₀ μ γ} {X : Finset Site} {j : ℕ}
    {R : ℝ → Table.Map (State I Z m n)} {y : ℝ → Table.Map G.Tone}

open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands)
open Real (exp)

variable {L : Reading (Label.State I Z G u₀ q X)}

omit [Fintype κ] in
theorem actual
    (h : Room m G u₀ q X n (Slot.scale F j))
    (d : Route.Trace.Chart.Budget m G n (Slot.scale F j) a θ c)
    (v : Atlas.Space) (hv : ‖v‖ = 1)
    (hf : 1 ≤ G.protect) (hu₀ : u₀ ≤ 1) (hμ : μ.val ≤ θ.val)
    (h₀ : y 0 = G.slice g μ.width) (hy : AnalyticAt ℝ y 0)
    (hR : AnalyticAt ℝ R 0)
    (hT : ∀ᶠ x in 𝓝 (0:ℝ), h.pull d v hv (R x) = Arc.unmarked hf hu₀ q X I Z μ g y θ x)
    (hl : ∀ k, L θ k = Arc.coeff 0 (h.pull d v hv ∘ R) k) :
    (∀ z : Z, ∀ s : ℝ, series L θ (Record.vacuum θ (Route.Body.initial I z G u₀ q X)) s = 1) ∧
    ∀ᶠ s : ℝ in 𝓝 0, ∀ z : Z, ∀ w,
      continuation L θ w s =
        (series L θ (Record.vacuum θ (Route.Body.initial I z G u₀ q X)) s : ℂ) *
          ↑(N.eval _ w (Arc.unmarked hf hu₀ q X I Z μ g y θ s)) := by
  have ht := ((h.pull (I := I) (Z := Z) d v hv).analyticAt _).comp hR
  have he (z : Z) (s : ℝ) :
      series L θ (Record.vacuum θ (Route.Body.initial I z G u₀ q X)) s = 1 := by
    refine unit_series ht hl _ ?_ s
    filter_upwards [hT,Arc.unmarked_vacuum (repricing h₀ hy) hf hu₀ q X I z] with x hx h
    rw [Function.comp_apply,hx]
    exact h θ hμ
  refine ⟨he,?_⟩
  filter_upwards [sums ht hl,hT] with s hs hu z w
  rw [he,Complex.ofReal_one,one_mul,hs,Function.comp_apply,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
