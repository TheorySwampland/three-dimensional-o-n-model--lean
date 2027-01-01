module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Point

/-! An analytic physical table for the entire spherical state space at any supported width. The interval is independent of the graph, mesh size and width. -/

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

namespace Input

variable (e : Input t η Y D δ Δ r)

def raw (b : Book κ) (m : Model F) (x : ℝ) (_ : Label I Z) (g : Graph) : ℝ :=
  read x (e.value b m g)

theorem tables (hf : Fit F) (he : F.ends = b.ends)
    (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : Grade.Sample t b η C A Δ, Matches Y D δ (u i) p)
    (hc : Admissible t b η (Y 0) (D 0) Δ m) (ha : m.loss ≤ a.val)
    (hn : 0 < n) (hm : m.radius*(1/(n:ℝ)) ≤ 1) (I Z : Type) :
    ∃ T : ℝ → Table.Map (State I Z m n), AnalyticAt ℝ T 0 ∧
      ∀ x : ℝ, |x| < r/2 → ∀ y, Surface.charge a y * T x y = read x (e.value b m y.2.val) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < 1/(n:ℝ) := one_div_pos.mpr (zero_lt_one.trans_le hn')
  have hs' : 1/(n:ℝ) ≤ 1 := (div_le_one (zero_lt_one.trans_le hn')).mpr hn'
  let B := farCost (K₀) (P₀) (D₀) (Atlas.Gap.allowance*((1/(n:ℝ))^3)⁻¹)
  have hb : 0 ≤ B := mul_nonneg
    (mul_nonneg (zero_le_one.trans (sheetBound_one t η (Y 0))) (Real.exp_pos _).le)
    (Real.exp_pos _).le
  have h₁ : ∀ᶠ i in ℓ, Measurable (fun y : State I Z m n => read (u i) (e.fraction b a y)) := by
    filter_upwards [hp,e.small hu] with i hi hx
    obtain ⟨p,hi⟩ := hi
    exact e.fraction_measurable hf p hi hx m a I Z n
  have h₂ (y : State I Z m n) (z : ℂ) (hz : z ∈ domain r) :
      ‖point z (e.fraction b a y)‖ ≤ B :=
    e.fraction_le b y ha hb (e.registered hf he hu hp hc hz y.2.property hs hm hs')
  obtain ⟨T,hT,hx⟩ := Extension.tables e.pos hu h₁ h₂
  refine ⟨T,hT,fun x ht y => ?_⟩
  rw [hx x ht,fraction_read,mul_inv_cancel_left₀ (charge_pos a y).ne']

theorem reads {T : ℝ → Table.Map (State I Z m n)}
    (h : ∀ x : ℝ, |x| < r/2 → ∀ y, Surface.charge a y * T x y = read x (e.value b m y.2.val)) :
    Reads a T 0 (fun _ => 1) (e.raw b m) := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (half_pos e.pos)] with x hx y
  rw [one_mul]
  exact h x (by simpa [Real.norm_eq_abs] using hx) y

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
