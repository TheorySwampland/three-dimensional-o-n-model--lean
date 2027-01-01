module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Movement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Agreement

/-! A raw conformal sample compares the two poles on every permitted location. Reuse the central budget for all complex evaluations. -/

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

namespace Input

variable (e : Input t η Y D δ Δ r)

theorem raw_compatible (hf : Fit F) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : S, Fits Y D δ (u i) p)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Mixed.Magnetic.Compatible e.L (induced e.L v w) v w := by
  intro y hy
  refine sampled e.pos hu ?_
  filter_upwards [hp,e.small hu] with i hi hx
  obtain ⟨p,hi⟩ := hi
  have ha := e.raw_aligned hf p hi hx
  have hd := Mixed.Magnetic.Raw.agree p.exchangeable p.continuous p.conformal hv hw
  exact ((translated ha v w).moment y).trans ((hd y hy).trans (ha.moment y).symm)

theorem raw_cost (hf : Fit F) (he : F.ends = b.ends)
    (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : S, Fits Y D δ (u i) p)
    (hz : z ∈ domain r) (hw : ‖w‖ = 1) :
    Pocket.Cost b e.L e.V F (evaluate r z) w (K₀) (C₀) (H₀) (M₀) (A₀) (P₀) (D₀) := by
  have ht : Mixed.Terminal.Width F b.unit (K₀) :=
    (div_le_iff₀ b.unit.property).mp (le_max_right _ _)
  have hc := zero_le_one.trans (sheetBound_one t η (Y 0))
  have hv := e.raw_estimate hf hu hp hz
  refine ⟨hf,he,Extension.rate ..,hw,ht,le_max_left ..,bound_one ..,e.desk hz b _,
    mul_nonneg hc (Real.exp_pos _).le,mul_nonneg η.nonneg (gapRate_pos _).le,
    fun v _ => ⟨_,e.raw_changes hf hu hp v w _,e.multiplier_le hz le_rfl (by norm_num)⟩,
    fun v _ => ⟨_,e.raw_changes hf hu hp v w _,e.multiplier_le hz (by norm_num) le_rfl⟩,
    hv,fun v hv' => (e.raw_compatible hf hu hp hv' hw).estimate b e.V hf hv⟩

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
