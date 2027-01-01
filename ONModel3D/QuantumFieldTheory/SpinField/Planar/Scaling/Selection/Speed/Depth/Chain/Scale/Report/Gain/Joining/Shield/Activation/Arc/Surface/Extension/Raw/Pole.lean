module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Printed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Independent

/-! Switch from the selected pole to the sampled Euclidean chart using only the conformal change of coordinates and the clearance of the actual placed graph. -/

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

theorem raw_pole (h : Room m G u₀ q X n (Slot.scale F j)) (hf : Fit F)
    (p : S) (hp : Fits Y D δ x p) (hx : |x| < r)
    (v : Atlas.Space) (hv : ‖v‖ = 1) (w : Label.State I Z G u₀ q X) :
    read x (e.value b m (h.place v hv w).2.val) =
      (h.place v hv w).2.val.value v b p.L p.D F := by
  let g := (h.place v hv w).2.val
  have hg := (h.place v hv w).2.property
  have hr (i : Fin g.word.1) : m.guard * g.finalScale F.ratio.val i ≤ 1 :=
    (h.last_le w.2 v hv i).trans h.reach
  rw [value,e.raw_graph hf p hp hx]
  refine Mixed.Magnetic.Raw.independence p hf hg.2.1 m.spacing hg.2.2.1 hv ?_ hr
  intro i
  have hi := hg.2.2.1 i
  have he : g.pole i = v := rfl
  change m.guard * g.finalScale F.ratio.val i ≤ dist (g.point i) (-g.pole i) at hi
  rw [he] at hi
  exact (mul_le_mul_of_nonneg_right (half_le_self (zero_le_one.trans m.guard_pos))
    (g.final_pos F.ratio_ge i).le).trans hi

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
