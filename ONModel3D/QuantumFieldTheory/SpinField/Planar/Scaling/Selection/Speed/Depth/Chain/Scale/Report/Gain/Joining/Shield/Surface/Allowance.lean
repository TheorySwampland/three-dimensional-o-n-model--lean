module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Zero
import Mathlib.Tactic.Positivity

/-! Keeping the same stored desk, the zero exponent removes the exterior distance cost and only decreases the one-packet budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ}
open Network Network.Flow Network.Flow.Mark

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {η : Wide} {Y : ℝ → Table.Map F.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ : ℝ}

open Spherical Spherical.Mixed Spherical.Mixed.Terminal
open Spherical.Mixed.Pocket
open Spherical.Mixed.Magnetic (base mark mark_pos slope height scalar_le bound bound_one width)
open Spherical.Projection.Registration (Model)
open Real (exp)

variable {b : Book κ} {C A : ℝ} {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}
    {w : Atlas.Space} {m : Model F} {V : Flow.Family → ℝ}

local notation "S" => Grade.Raw t b η C A Δ
local notation "K₀" => width F b
local notation "H₀" => bound F Δ
local notation "A₀" => mark t η
local notation "C₀" => base t η
local notation "P₀" => height (sheetBound t η (Y 0)) η
local notation "D₀" => slope F η
local notation "M₀" => allowance b (bound F Δ * base t η) (matrixBound (D 0))

namespace Input

variable (e : Input t η Y D δ Δ r)

theorem zero_cost (hV : Steady F.cost F.period_pos o V)
    (h₀ : Y 0 = F.slice t.sheet η.width) (hf : Fit F) (he : F.ends = b.ends)
    (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : S, Fits Y D δ (u i) p) (hw : ‖w‖ = 1) :
    Pocket.Cost b e.L e.V F (evaluate r 0) w (K₀) (C₀) (H₀) (M₀) (A₀) (P₀) 0 := by
  have h := e.raw_cost hf he hu hp (Metric.mem_ball_self e.pos) hw
  have hv := e.zero_estimate hV h₀ hf hu hp
  exact ⟨hf,he,h.rate,hw,h.width,h.enough,h.high,h.desk,h.pos,le_rfl,
    h.legs,h.labels,hv,fun v hv' => (e.raw_compatible hf hu hp hv' hw).estimate b e.V hf hv⟩

local notation "I₀" => itemCost F (K₀) (M₀) (C₀) (H₀) (P₀) (A₀) 0 m.loss (stretchBy m (K₀))

theorem zero_budget
    (c : Pocket.Cost b e.L e.V F (evaluate r 0) w (K₀) (C₀) (H₀) (M₀) (A₀) (P₀) 0)
    (hc : Admissible t b η (Y 0) (D 0) Δ m) :
    0 ≤ (I₀) ∧ (I₀) ≤ m.cost := by
  have hp := c.pos
  have ha := c.rate.positive
  have hm := c.desk.pos
  have he := m.loss_pos
  have hu := zero_lt_one.trans_le (c.rate.large.trans c.base)
  have hd : 0 ≤ (D₀) := mul_nonneg η.nonneg (gapRate_pos _).le
  have hw : 0 ≤ waste (4*(16*(K₀))*F.period) :=
    mul_nonneg (mul_nonneg (by positivity) Network.Volume.unitVolume_pos.le) (by positivity)
  have hq : 0 ≤ Pocket.charge (K₀) (D₀) := by
    unfold Pocket.charge inflation
    exact mul_nonneg hd (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans c.large) _))
  have hv : 0 ≤ Real.log (stretchBy m (K₀)) := Real.log_nonneg (stretch_one m c.width_pos)
  constructor
  · unfold itemCost
    positivity
  refine le_trans ?_ hc.1
  change (I₀) ≤ itemCost F (K₀) (M₀) (C₀) (H₀) (P₀) (A₀) (D₀) m.loss (stretchBy m (K₀))
  unfold itemCost
  rw [show Pocket.charge (K₀) 0 = 0 from zero_mul _,zero_mul,zero_mul,Real.exp_zero,mul_one]
  refine (le_mul_of_one_le_right (by positivity) (Real.one_le_exp
    (mul_nonneg (mul_nonneg hq Atlas.Gap.outerCost_pos.le) hv))).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (max_le_max le_rfl ?_) (by positivity)) (Real.exp_pos _).le
  unfold Pocket.multiplier
  rw [zero_mul,Real.exp_zero,mul_one]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hd hw))) ha.le

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
