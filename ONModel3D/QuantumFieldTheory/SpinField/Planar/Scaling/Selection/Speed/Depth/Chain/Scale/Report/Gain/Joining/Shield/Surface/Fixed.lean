module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Static
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background.Forward

/-! For the same admissible family at every auxiliary center, bound the zeroth Taylor coefficient without charging the background cloud. -/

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

open Acceleration.Start.Global

variable {α I Z : Type} [Fintype α] (q : α → Atlas.Space) (d : α → ℝ)
    (hd : ∀ i, 0 < d i) {a : Wide} {n : ℕ} {T : ℝ → Table.Map (State I Z m n)}

theorem zero_observation (hV : Steady F.cost F.period_pos o V)
    (h₀ : Y 0 = F.slice t.sheet η.width) (hf : Fit F) (he : F.ends = b.ends)
    (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : S, Fits Y D δ (u i) p)
    (hc : Admissible t b η (Y 0) (D 0) Δ m) (ha : m.loss ≤ a.val)
    (hn : 0 < n) (hm : m.radius*(1/(n:ℝ)) ≤ 1)
    (ht : AnalyticAt ℝ T 0) (hr : Reads a T 0 (fun _ => 1) (e.raw b m))
    (y : State I Z m n) :
    |coeff 0 (Background.reprice q d hd (le_refl a.val) ∘ T) 0 y| ≤ (P₀) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < 1/(n:ℝ) := one_div_pos.mpr (zero_lt_one.trans_le hn')
  have hs' : 1/(n:ℝ) ≤ 1 := (div_le_one (zero_lt_one.trans_le hn')).mpr hn'
  have hv := e.zero_graph q d hd hV h₀ hf he hu hp hc ha y.2.property hs hm hs'
  have hy : Surface.charge a y * T 0 y = 1 * e.raw b m 0 y.1 y.2.val := hr.self_of_nhds y
  apply le_of_mul_le_mul_left _ (Background.price_pos m q d (1/(n:ℝ)) a y.2.val)
  rw [← abs_of_pos (Background.price_pos m q d (1/(n:ℝ)) a y.2.val),← abs_mul,
    Background.reprice_coeff q d hd (le_refl a.val) ht,Arc.zero ht,hy,one_mul,
    abs_of_pos (Background.price_pos ..),mul_comm _ (P₀)]
  exact hv

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
