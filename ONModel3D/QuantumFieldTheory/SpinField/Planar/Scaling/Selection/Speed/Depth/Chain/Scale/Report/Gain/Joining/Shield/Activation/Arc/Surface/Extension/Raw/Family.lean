module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Family

/-! Organize all measured widths on the same physical analytic interval. The central budget is fixed before the mesh and before the trial labels. -/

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

local notation "S" => Grade.Raw t b η C A Δ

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

namespace Input

variable (e : Input t η Y D δ Δ r)

theorem raw_family (hf : Fit F) (he : F.ends = b.ends) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : S, Fits Y D δ (u i) p)
    (hc : Admissible t b η (Y 0) (D 0) Δ m)
    (hn : 0 < n) (hm : m.radius*(1/(n:ℝ)) ≤ 1) (I Z : Type) :
    ∃ T : Wide → ℝ → Table.Map (State I Z m n), (∀ a, AnalyticAt ℝ (T a) 0) ∧
      (∀ a, m.loss ≤ a.val → Reads a (T a) 0 (fun _ => 1) (e.raw b m)) ∧
      ∀ x : ℝ, |x| < r/2 → ∀ a : Wide, m.loss ≤ a.val → ∀ y,
        Surface.charge a y * T a x y = read x (e.value b m y.2.val) := by
  have h (a : Wide) : ∃ T : ℝ → Table.Map (State I Z m n), AnalyticAt ℝ T 0 ∧
      (m.loss ≤ a.val → ∀ x : ℝ, |x| < r/2 → ∀ y,
        Surface.charge a y * T x y = read x (e.value b m y.2.val)) := by
    by_cases ha : m.loss ≤ a.val
    · obtain ⟨T,hT,hx⟩ := e.raw_tables hf he hu hp hc ha hn hm I Z
      exact ⟨T,hT,fun _ => hx⟩
    exact ⟨fun _ => 0,analyticAt_const,fun h => absurd h ha⟩
  choose T hT hx using h
  exact ⟨T,hT,fun a ha => e.reads (hx a ha),fun x hu a ha => hx a ha x hu⟩

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
