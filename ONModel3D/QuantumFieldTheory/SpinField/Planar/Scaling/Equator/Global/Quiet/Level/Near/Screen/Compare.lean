module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Screen.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local comparison of two full magnetic backgrounds. Only
one of the lower bounds is required on the common inner ball.
All constants are uniform in the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Screen

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Collision (Window)
open QFTInfra.Foundation (Point)
open Ward (atField)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {c Δ m δ ε C s A B : ℝ} {x : Point 2}
    {a b f : RealTest} {F G : Point 2 → ℝ} {X Y : Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w))

def cost (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) (C ε : ℝ) :=
  C * (ε^(-Δ) * ‖reading hu (Mean.sample one_pos 0)‖)

theorem cost_nonneg (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) (hC : 0 ≤ C)
    (hε : 0 < ε) : 0 ≤ cost hu C ε := by unfold cost; positivity

include hc in
theorem compact (h : Shields hu δ (m*s) C)
    (hm : 0 < m) (hs : 0 < s) (hε : 0 < ε) (hfit : m*ε ≤ 2)
    (ha : Window a) (hb : Window b)
    (hl : ∀ y, radius (y-x) ≤ s → δ*m^(3-Δ) ≤ a y)
    (ht : ∀ y, radius (y-x) ≤ 2*s → a y = b y) :
    |atField (reading hu a) (reading hu (Mean.sample hε x)) -
      atField (reading hu b) (reading hu (Mean.sample hε x))| ≤
      cost hu C ε * (‖reading hu a‖ + ‖reading hu b‖) := by
  obtain ⟨q,hq,h₁,h₂,h₃⟩ := common ha hb hs ht
  have he (y) (hy : radius (y-x) ≤ s) : a y = b y := ht y (by linarith only [hy,hs])
  have hu' := h.local_bound hc hm hε hfit x hq ha h₁ hl h₃
  have hv' := h.local_bound hc hm hε hfit x hq hb h₂ (fun y hy => (hl y hy).trans_eq (he y hy))
    (fun y hy => (h₃ y hy).trans (he y hy))
  rw [mul_add]
  rw [abs_sub_comm] at hv'
  exact (abs_sub_le _ _ _).trans (add_le_add hu' hv')

include hr in
theorem converges (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (h : ContDiff ℝ ∞ F) (hf : Upper (3-Δ) A F) (hx : Density.Bulk hu F X)
    (f : RealTest) :
    Tendsto (fun n => atField (reading hu (exhaust h n)) (reading hu f)) atTop
      (𝓝 (atField X (reading hu f))) := by
  have he := series h hf
  have ht := Ward.mean_limit hr hu he.window (hx.limit hΔ he)
    (f := fun _ => f) tendsto_const_nhds
  simp_rw [Ward.mean_reading hu] at ht
  exact ht

include hc hr in
theorem compare (h : Shields hu δ (m*s) C) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hm : 0 < m) (hs : 0 < s) (hε : 0 < ε) (hfit : m*ε ≤ 2)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hf : Upper (3-Δ) A F) (hg : Upper (3-Δ) B G)
    (hx : Density.Bulk hu F X) (hy : Density.Bulk hu G Y)
    (hl : ∀ y, radius (y-x) ≤ s → δ*m^(3-Δ) ≤ F y)
    (ht : ∀ y, radius (y-x) ≤ 2*s → F y = G y) :
    |atField X (reading hu (Mean.sample hε x)) - atField Y (reading hu (Mean.sample hε x))| ≤
      cost hu C ε * (‖X‖ + ‖Y‖) := by
  have h₁ := converges hr hΔ hF hf hx (Mean.sample hε x)
  have h₂ := converges hr hΔ hG hg hy (Mean.sample hε x)
  have h₃ := hx.limit hΔ (series hF hf)
  have h₄ := hy.limit hΔ (series hG hg)
  refine le_of_tendsto_of_tendsto (h₁.sub h₂).abs
    ((h₃.norm.add h₄.norm).const_mul (cost hu C ε)) ?_
  filter_upwards [exhaust_local hF (2*s) x,exhaust_local hG (2*s) x] with n hn hn'
  refine compact hc h hm hs hε hfit ((exhausts hF hf).window n) ((exhausts hG hg).window n)
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [hn y (by linarith only [hy,hs])]
    exact hl y hy
  rw [hn y hy,hn' y hy,ht y hy]

def error (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) (C ε A : ℝ) :=
  cost hu C ε * (2*A * √|energy Δ (Sphere.weight (3-Δ))|)

include hc hr in
theorem bound (h : Shields hu δ (m*s) C) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hm : 0 < m) (hs : 0 < s) (hε : 0 < ε) (hfit : m*ε ≤ 2) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hf : Upper (3-Δ) A F) (hg : Upper (3-Δ) A G)
    (hx : Density.Bulk hu F X) (hy : Density.Bulk hu G Y)
    (hl : ∀ y, radius (y-x) ≤ s → δ*m^(3-Δ) ≤ F y)
    (ht : ∀ y, radius (y-x) ≤ 2*s → F y = G y) :
    |atField X (reading hu (Mean.sample hε x)) - atField Y (reading hu (Mean.sample hε x))| ≤
      error hu C ε A := by
  refine (compare hc hr h hΔ hm hs hε hfit hF hG hf hg hx hy hl ht).trans
    (mul_le_mul_of_nonneg_left ?_ (cost_nonneg hu hC hε))
  exact (add_le_add (price_bound hΔ hA hF hf hx) (price_bound hΔ hA hG hg hy)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Screen
end
