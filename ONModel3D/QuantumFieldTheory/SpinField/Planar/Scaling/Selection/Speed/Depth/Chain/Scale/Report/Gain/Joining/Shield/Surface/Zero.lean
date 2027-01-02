module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Registered

/-! The reference slice in a stationary family is readable at width zero, even when the analytic curve uses a positive width. -/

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

theorem zero_load (hV : Steady F.cost F.period_pos o V)
    (h₀ : Y 0 = F.slice t.sheet η.width) (y : Flow.Family) :
    t.a^Grade.total y * ‖point 0 (e.U y)‖ ≤
      sheetBound t η (Y 0) * load F.ratio.val F.cost 0 y := by
  let ξ : Wide := ⟨0,le_rfl,zero_le_one⟩
  have hv := t.value_bound ξ (F.slice t.sheet ξ.width) y
  rw [Grade.Gain.actual,t.down_slice,F.put_slice,hV ξ,F.put_slice] at hv
  rw [← Complex.ofReal_zero,real_value,Complex.norm_real,Real.norm_eq_abs,
    e.scalar y _ (by simpa using e.pos),h₀,Grade.Gain.actual,t.down_slice,F.put_slice,
    hV η,sheetBound,F.put_slice]
  exact hv.trans (mul_le_mul_of_nonneg_right
    (max_le (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right zero_le_one))
    (load_pos F.ratio.property F.cost_pos _ _).le)

open Speed.Depth.Radial.Magnetic.Word

omit [Fintype κ] in
theorem zero_fee {R : ℝ} (hR : 0 ≤ R) (t : Grade.Gain F o) (η : Wide)
    (y : Flow.Family) :
    R * load F.ratio.val F.cost 0 y / t.a^Grade.total y ≤
      fee (base t η) (mark t η) y * height R η := by
  let ξ : Wide := ⟨0,le_rfl,zero_le_one⟩
  have he : exp ξ.val ≤ exp η.val := Real.exp_le_exp.mpr η.nonneg
  have hu : base t ξ ≤ base t η :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left he
      (mul_nonneg F.cost_pos.le (zero_le_one.trans t.one)))
  have hv : mark t ξ ≤ mark t η :=
    mul_le_mul_of_nonneg_left he (div_pos (markPrice_pos F.ratio.property)
      (zero_lt_one.trans_le t.one)).le
  have hc := scalar_le (v := y) hR t ξ
  have hξ : slope F ξ = 0 := zero_mul _
  rw [hξ,zero_mul,Real.exp_zero,mul_one] at hc
  have hb (a : Wide) : 0 ≤ base t a := zero_le_one.trans (le_max_left ..)
  exact hc.trans (mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ (hb ξ) hu _) (pow_le_pow_left₀ (mark_pos t ξ).le hv _)
      (pow_nonneg (mark_pos t ξ).le _) (pow_nonneg (hb η) _))
    (mul_le_mul_of_nonneg_left he hR) (mul_nonneg hR (Real.exp_pos _).le)
    (mul_nonneg (pow_nonneg (hb η) _) (pow_nonneg (mark_pos t η).le _)))

theorem zero_estimate (hV : Steady F.cost F.period_pos o V)
    (h₀ : Y 0 = F.slice t.sheet η.width) (hf : Fit F) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : S, Fits Y D δ (u i) p) :
    Mixed.Terminal.Estimate b e.L e.V F (evaluate r 0) (C₀) (A₀) (P₀) 0
      (fun _ => True) := by
  intro y hy ht _
  change ‖point 0 (e.L (b.state e.L e.V F y))‖ ≤ _
  rw [← b.state_eq e.L e.V (e.raw_printed hf hu hp) hy ht,zero_mul,Real.exp_zero,mul_one]
  refine le_trans ?_ (zero_fee (zero_le_one.trans (sheetBound_one t η (Y 0))) t η y)
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans_le t.one) _),mul_comm]
  exact e.zero_load hV h₀ y

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
