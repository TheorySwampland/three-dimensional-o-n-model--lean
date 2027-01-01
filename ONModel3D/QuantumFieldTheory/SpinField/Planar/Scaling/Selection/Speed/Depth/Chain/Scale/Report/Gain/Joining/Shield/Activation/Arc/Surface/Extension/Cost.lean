module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Budget
import Mathlib.Tactic.Positivity

/-! Pay for the original chart and every admissible transported chart from the same central data. This is the complete input of the global mixed-graph estimate. -/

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

namespace Input

variable (e : Input t η Y D δ Δ r)

theorem cost (hf : Fit F) (he : F.ends = b.ends)
    (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : Grade.Sample t b η C A Δ, Matches Y D δ (u i) p)
    (hz : z ∈ domain r) (hw : ‖w‖ = 1) :
    Pocket.Cost b e.L e.V F (evaluate r z) w (K₀) (C₀) (H₀) (M₀) (A₀) (P₀) (D₀) := by
  have ht : Mixed.Terminal.Width F b.unit (K₀) :=
    (div_le_iff₀ b.unit.property).mp (le_max_right _ _)
  have hc := zero_le_one.trans (sheetBound_one t η (Y 0))
  have hv := e.estimate hf hu hp hz
  refine ⟨hf,he,Extension.rate ..,hw,ht,le_max_left ..,bound_one ..,e.desk hz b _,
    mul_nonneg hc (Real.exp_pos _).le,mul_nonneg η.nonneg (gapRate_pos _).le,
    fun v _ => ⟨_,e.changes hf hu hp v w _,e.multiplier_le hz le_rfl (by norm_num)⟩,
    fun v _ => ⟨_,e.changes hf hu hp v w _,e.multiplier_le hz (by norm_num) le_rfl⟩,
    hv,fun v hv' => (e.compatible hf hu hp hv' hw).estimate b e.V hf hv⟩

theorem item_nonneg
    (hc : Pocket.Cost b e.L e.V F (evaluate r z) w (K₀) (C₀) (H₀) (M₀) (A₀) (P₀) (D₀))
    (m : Model F) : 0 ≤ itemBudget t b η (Y 0) (D 0) Δ m.loss m.radius := by
  have hu := zero_lt_one.trans_le (hc.rate.large.trans hc.base)
  have hh := m.loss_pos
  unfold itemBudget itemCost
  positivity

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
