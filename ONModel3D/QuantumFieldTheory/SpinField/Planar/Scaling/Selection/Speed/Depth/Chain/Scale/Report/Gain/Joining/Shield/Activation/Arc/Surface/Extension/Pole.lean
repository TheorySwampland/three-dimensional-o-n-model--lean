module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Independent

/-! At an embedded chart every leg has the same pole. The internal clearance certificate itself permits the switch from the globally chosen pole back to that chart. -/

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

theorem pole (h : Room m G u₀ q X n (Slot.scale F j)) (hf : Fit F)
    (p : S) (v : Atlas.Space) (hv : ‖v‖ = 1) (w : Label.State I Z G u₀ q X) :
    Mixed.Magnetic.globalAt p m (h.place v hv w).2.val =
      (h.place v hv w).2.val.value v b p.L p.D F := by
  let g := (h.place v hv w).2.val
  have hg := (h.place v hv w).2.property
  have hr (i : Fin g.word.1) : m.guard * g.finalScale F.ratio.val i ≤ 1 :=
    (h.last_le w.2 v hv i).trans h.reach
  refine Graph.independence p hf hg.2.1 m.spacing hg.2.2.1 hv ?_ hr
  intro i
  have hi := hg.2.2.1 i
  have he : g.pole i = v := rfl
  change m.guard * g.finalScale F.ratio.val i ≤ dist (g.point i) (-g.pole i) at hi
  rw [he] at hi
  exact (mul_le_mul_of_nonneg_right (half_le_self (zero_le_one.trans m.guard_pos))
    (g.final_pos F.ratio_ge i).le).trans hi

theorem physical (h : Room m G u₀ q X n (Slot.scale F j))
    (d : Route.Trace.Chart.Budget m G n (Slot.scale F j) a θ c)
    (hf : Fit F) (p : S) (P : Stamp hr c g (y x))
    (hb : P.b = b) (hL : P.L = p.L) (hD : P.D = p.D)
    {T : Table.Map (State I Z m n)}
    (hT : ∀ v, Surface.charge a v * T v = Mixed.Magnetic.globalAt p m v.2.val)
    (v : Atlas.Space) (hv : ‖v‖ = 1) (w : Label.State I Z G u₀ q X) :
    Slot.price G θ.val w.2.val * h.pull d v hv T w =
      Flow.value G.cost G.period_pos (G.put g μ.width (y x)) μ.width w.2.val := by
  rw [h.pull_apply,← mul_assoc,Surface.ratio_eq,mul_assoc,hT,pole h hf p]
  have he := h.physical v hv hf P w
  rw [hb,hL,hD] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
