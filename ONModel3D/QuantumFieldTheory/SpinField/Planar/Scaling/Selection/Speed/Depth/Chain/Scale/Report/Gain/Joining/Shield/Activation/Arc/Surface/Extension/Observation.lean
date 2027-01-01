module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Sample

/-! The same actual chart is read by the spherical table and the Euclidean unmarked table along the physical sequence. Analyticity of the two whole tables gives equality of their germs. -/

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

omit [Fintype κ] in
theorem repricing (h₀ : y 0 = G.slice g μ.width) (hy : AnalyticAt ℝ y 0) :
    Acceleration.Start.Local.Repricing G G 1 μ g g y y := by
  refine ⟨one_pos,rfl,rfl,rfl,h₀,h₀,hy,hy,fun t => ?_⟩
  funext w
  rw [Calibration.High.weight,one_pow,one_mul]

theorem observation
    (h : Room m G u₀ q X n (Slot.scale F j))
    (d : Route.Trace.Chart.Budget m G n (Slot.scale F j) a θ c)
    (v : Atlas.Space) (hv : ‖v‖ = 1)
    (hf : Fit F) (hμ : μ.val ≤ θ.val)
    (h₀ : y 0 = G.slice g μ.width) (hy : AnalyticAt ℝ y 0)
    (hR : AnalyticAt ℝ R 0) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : Grade.Sample t b η C A Δ, ∃ P : Stamp hr c g (y (u i)),
      P.b = b ∧ P.L = p.L ∧ P.D = p.D ∧
      ∀ W, Surface.charge a W * R (u i) W = Mixed.Magnetic.globalAt p m W.2.val) :
    ∀ᶠ x in 𝓝 (0:ℝ), h.pull d v hv (R x) =
      Arc.unmarked hr.fit.one (hr.upper.le.trans (half_le_self zero_le_one)) q X I Z μ g y θ x := by
  have h₁ := ((h.pull (I := I) (Z := Z) d v hv).analyticAt _).comp hR
  have h₂ := Arc.unmarked_analytic (repricing h₀ hy) hr.fit.one
    (hr.upper.le.trans (half_le_self zero_le_one)) q X I Z
  have h₃ := Arc.unmarked_value (repricing h₀ hy) hr.fit.one
    (hr.upper.le.trans (half_le_self zero_le_one)) q X I Z
  refine (h₁.frequently_eq_iff_eventually_eq (h₂.self_of_nhds θ)).mp ?_
  refine hu.frequently (Eventually.frequently ?_)
  filter_upwards [hp,(hu.mono_right nhdsWithin_le_nhds).eventually h₃] with i hi ht
  obtain ⟨p,P,hb,hL,hD,hT⟩ := hi
  refine Table.ext fun w => mul_left_cancel₀ (Slot.price_pos G θ.val w.2.val).ne' ?_
  rw [Function.comp_apply,physical (x := u i) (y := y) h d hf p P hb hL hD hT,ht θ hμ,
    Acceleration.Start.Transfer.amount,one_pow,one_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
