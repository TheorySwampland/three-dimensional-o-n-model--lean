module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Cost

/-! Apply the global estimate with the same stored constants as the completed chart. Only the proof of chart compatibility depends on the sampled arc. -/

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

theorem raw_registered (hf : Fit F) (he : F.ends = b.ends) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : S, Fits Y D δ (u i) p)
    (hc : Admissible t b η (Y 0) (D 0) Δ m)
    {I : Type} {q : I → Atlas.Space} {d : Finset I} {g : Graph}
    (hz : z ∈ domain r) (hg : m.Valid q s d g)
    (hs : 0 < s) (hm : m.radius*s ≤ 1) (hs' : s ≤ 1) :
    ‖point z (e.value b m g)‖ ≤
      farCost (K₀) (P₀) (D₀) (Atlas.Gap.allowance*(s^3)⁻¹) * m.price s g := by
  have hd := e.raw_cost hf he hu hp hz (Graph.chosen_norm m.guard F.ratio.val g)
  have ht := Mixed.Magnetic.paid (m := m) (M := (M₀)) (Δ := Δ) (b := b)
    (e.item_nonneg hd m) hc.1 hc.2.1 hc.2.2 g s
  exact (worldwide hg hs hm hs' m.loss_pos hd).trans
    (mul_le_mul_of_nonneg_left ht (mul_nonneg hd.pos (Real.exp_pos _).le))

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
