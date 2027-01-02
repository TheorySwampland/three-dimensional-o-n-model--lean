module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Reading

/-! The true raw samples fund the same table radius at every resolution, with no uniform bound on the individual table norms required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

open Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
open Spherical.Mixed.Pocket
open Mark (Book)
open Filter
variable [Fintype κ] {o : F.Tables} {t : Grade.Gain F o}
    {Y : ℝ → Table.Map F.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ r : ℝ} {b : Book κ} {C A : ℝ}
    {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ} {a : Wide}
    (e : Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.Input t η Y D δ Δ r)
    (hf : Fit F) (he : F.ends = b.ends)
    (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : Grade.Raw t b η C A Δ, Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.Fits Y D δ (u i) p)
    (hc : Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.Admissible t b η (Y 0) (D 0) Δ M) (ha : M.loss ≤ a.val)
    (hn : 0 < m) (hm : M.radius*(1/(m:ℝ)) ≤ 1)
    {R : ℝ → Table.Map (Surface.State I Z M m)}
    (hR : AnalyticAt ℝ R 0)
    (hr : ∀ x : ℝ, |x| < r/2 → ∀ w, Surface.charge a w * R x w =
      read x (e.value b M w.2.val))
local notation "K₀" => Spherical.Mixed.Magnetic.width F b
local notation "P₀" => Spherical.Mixed.Magnetic.height (sheetBound t η (Y 0)) η
local notation "D₀" => Spherical.Mixed.Magnetic.slope F η
set_option maxHeartbeats 1200000

include hf he hu hp hc ha hn hm hR hr

theorem registered_series {x : ℝ} (hx : |x| < r/2) :
    HasSum (fun j => x^j • coeff 0 R j) (R x) ∧
      Summable (fun j => ‖x^j • coeff 0 R j‖) := by
  have hn' : 1 ≤ (m:ℝ) := by exact_mod_cast hn
  have hs : 0 < 1/(m:ℝ) := one_div_pos.mpr (zero_lt_one.trans_le hn')
  have hs' : 1/(m:ℝ) ≤ 1 := (div_le_one (zero_lt_one.trans_le hn')).mpr hn'
  let B := farCost (K₀) (P₀) (D₀) (Atlas.Gap.allowance*((1/(m:ℝ))^3)⁻¹)
  have hb : 0 ≤ B := mul_nonneg
    (mul_nonneg (zero_le_one.trans (sheetBound_one t η (Y 0))) (Real.exp_pos _).le)
    (Real.exp_pos _).le
  refine uniform_series (f := e.fraction b a) (B := B) e.pos hR ?_ ?_ hx
  · intro y hy w
    rw [Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.Input.fraction_read,← hr y hy w,inv_mul_cancel_left₀ (Surface.charge_pos a w).ne']
  intro w z hz
  exact e.fraction_le b w ha hb (e.raw_registered hf he hu hp hc hz w.2.property hs hm hs')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
