module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reopening the right angle with a small coefficient

Choose the relative height after the constant in the band estimate
has been fixed. The historical arm price has already been bounded
on each finite interval. No future supremum of this price is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Reverse.Bootstrap
open Loop.Variation
open Window.Pulse.Tube (Box)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {b K c d C G κ r e : ℝ} {v f : ℝ → ℝ}

def Modulus (S : Finset Sweep.Site → ℝ) (C : ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ r > (0:ℝ), ∀ e > (0:ℝ), e ≤ r/1000 →
    one S (6*r/5) (4*r) r e ≤ C * (1+(peak S (8*r/5)+v (8*r/5))) * √(e/r)

theorem small_height (hC : 0 < C) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/1024 ∧ 32*κ ≤ 1/1000 ∧ C * √(32*κ) ≤ 1/64 := by
  let a := min (1/100) ((1/64)/C)
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 1/100 := min_le_left ..
  have hd := mul_self_le_mul_self ha.le hb
  refine ⟨a^2 / 32,by positivity,by linarith only [hd],by linarith only [hd],?_⟩
  rw [show 32*(a^2/32) = a^2 by ring,sqrt_sq ha.le,mul_comm]
  exact (le_div_iff₀ hC).mp (min_le_right ..)

theorem Modulus.tip (h : Modulus S C v) (ha : Absorbed S v) (hC : 0 < C)
    (hv : ∀ r > (0:ℝ), 0 ≤ v r) (hm : MonotoneOn v (Ioi 0))
    (hk : 0 < κ) (hu : 32*κ ≤ 1/1000) (hs : C * √(32*κ) ≤ 1/64) :
    ∃ A ≥ (0:ℝ), ∀ r > (0:ℝ),
      16 * one S (6*(r/16)/5) (4*(r/16)) (r/16) (2*(κ*r)) ≤ A + (1/2)*v (8*r) := by
  obtain ⟨A,hA,hp⟩ := ha.control hm one_pos
  refine ⟨1+A,by positivity,fun r hr => ?_⟩
  have hb : 2*(κ*r) ≤ r/16/1000 := by
    linarith only [mul_le_mul_of_nonneg_right hu hr.le]
  have hi := h _ (by positivity) _ (by positivity) hb
  have hr' : 0 < 8*(r/16)/5 := by positivity
  have hn := hm hr' (show 0 < 8*r by positivity) (by linarith only [hr])
  have hm' : 1+(peak S (8*(r/16)/5)+v (8*(r/16)/5)) ≤ 1+A+2*v (8*r) := by
    linarith only [hn,hp _ hr']
  have heq : 2*(κ*r)/(r/16) = 32*κ :=
    (div_eq_iff (by positivity : r/16 ≠ 0)).mpr (by ring)
  rw [heq,mul_right_comm C] at hi
  have hv' := hv (8*r) (by positivity)
  have hj := hi.trans ((mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ C*√(32*κ))).trans
    (mul_le_mul_of_nonneg_right hs (by positivity)))
  linarith only [hj,hA]

theorem feedback (hs : StripEntropy S b) (he : ExteriorDecay S) (hf : Inner.FlipInvariant S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (h : Box S Λ R) (hc : 0 ≤ c) (hd : 0 < d)
    (hS : ∀ᵐ ω ∂Sweep.law, Window.Pulse.Tube.Box.Bound Λ R ω c d)
    (hG : 0 ≤ G) (hgap : ∀ r > (0:ℝ), r * stripGap S r ≤ G)
    (hC : 0 < C) (hb : Modulus S C v) (ha : Absorbed S v)
    (hv : ∀ r > (0:ℝ), 0 ≤ v r) (hm : MonotoneOn v (Ioi 0)) :
    ∃ A ≥ (0:ℝ), ∀ᶠ u : ℝ in atTop, ∀ H > (0:ℝ),
      u * (stripGap S u + Force.F S u H (u/4)) ≤
        A + 32 * Wedge.budget S u + (1/2) * v u := by
  obtain ⟨κ,hκ,hκ',hu,hsmall⟩ := small_height hC
  obtain ⟨A,hA,htip⟩ := hb.tip ha hC hv hm hκ hu hsmall
  obtain ⟨B,hB⟩ := Force.bound h hs.translate hc hd hS hκ hκ' hs he hf hk hh
  refine ⟨G + 8*|B| + A,by positivity,?_⟩
  have ht : Tendsto (fun u : ℝ => u/8) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually hB,eventually_gt_atTop (0:ℝ)] with u hF h₀ H hH
  have h₁ := hF u H (by linarith only [h₀]) hH
  rw [show 2*(u/8) = u/4 by ring] at h₁
  have h₂ := htip (u/8) (by positivity)
  rw [show 8*(u/8) = u by ring] at h₂
  have h₃ := (Wedge.budget_tail hs he hk hh (show 0 < u/8/2 by positivity)).trans
    (Wedge.budget_mono hs he hk hh (show 0 < u/8/2 by positivity) h₀
      (by linarith only [h₀]))
  linarith only [h₁,h₂,h₃,hgap u h₀,le_abs_self B]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope
end
