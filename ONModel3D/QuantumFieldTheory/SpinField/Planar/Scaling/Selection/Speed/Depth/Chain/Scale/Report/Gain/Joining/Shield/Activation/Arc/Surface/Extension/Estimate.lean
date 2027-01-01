module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Magnify

/-! Use the same marked price as the real sample. The estimate retains the gain for every occurrence in the family. -/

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

open Spherical.Mixed.Pocket
open Spherical.Mixed.Magnetic (base mark mark_pos slope height scalar_le bound bound_one width)

local notation "K₀" => width F b
local notation "H₀" => bound F Δ
local notation "A₀" => mark t η
local notation "C₀" => base t η
local notation "P₀" => height (sheetBound t η (Y 0)) η
local notation "D₀" => slope F η

def evaluate (r : ℝ) (z : ℂ) : Curve r →+ ℂ := (point z).toRingHom.toAddMonoidHom

theorem eval_const (r : ℝ) (z : ℂ) (c : ℝ) :
    ‖evaluate r z (algebraMap ℝ (Curve r) c)‖ = ‖c‖ := Complex.norm_real c

omit [Fintype κ] in
theorem rate (t : Grade.Gain F o) (η : Wide) (r : ℝ) (z : ℂ) :
    Mixed.Terminal.Rate (evaluate r z) (base t η) (mark t η) := by
  refine ⟨fun x y => ?_,?_,le_max_left ..,mark_pos t η⟩
  · change ‖point z (x*y)‖ ≤ ‖point z x‖ * ‖point z y‖
    rw [map_mul,norm_mul]
  change ‖point z (1 : Curve r)‖ ≤ 1
  rw [map_one,norm_one]

namespace Input

variable (e : Input t η Y D δ Δ r)

theorem estimate (hf : Fit F) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : Grade.Sample t b η C A Δ, Matches Y D δ (u i) p)
    (hz : z ∈ domain r) :
    Mixed.Terminal.Estimate b e.L e.V F (evaluate r z) (C₀) (A₀) (P₀) (D₀) (fun _ => True) := by
  intro y hy ht _
  change ‖point z (e.L (b.state e.L e.V F y))‖ ≤ _
  rw [← b.state_eq e.L e.V (e.printed hf hu hp) hy ht]
  have hc := zero_le_one.trans (sheetBound_one t η (Y 0))
  refine le_trans ?_ (scalar_le (v := y) hc t η)
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans_le t.one) _),mul_comm]
  exact e.paid y z hz

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
