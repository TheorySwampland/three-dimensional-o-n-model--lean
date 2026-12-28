module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Fisher
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Permutation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Fix the grid, terminal index, response thresholds and local
prediction price on one pair of radii, before sampling. The mesh
width and all fixed comparison constants can be chosen in advance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Filter NonGaussian Threshold

structure Setup (ν : State) (α C K U A T : ℝ) (R j J f : ℕ) : Prop where
  resolution : Resolution ν α C (ratio R j) (step J) (2^j)
  stop : Stop α J (Q ν (2^j) (ratio R j)) (D ν (2^j) (ratio R j)) f
  room : K * ratio R j ^ sigma α (step J) ≤ ((2:ℝ)^j)
  response : ResponseThreshold α (step J) A T (ratio R j)
  price : U * C * allowance α C K (ratio R j) ≤ 1
  spare : 8 ≤ ratio R j ^ epsilon α
  large : 343 ≤ ratio R j

variable {ν : State} {α C K U A T : ℝ} {R j J f p : ℕ}

theorem Growth.setup (a : Growth ν α C) (hh : 0 < step J) (hf : step J ≤ epsilon α)
    (K U A T : ℝ) : ∀ᶠ N : ℝ in atTop, ∀ R j p : ℕ,
      ratio R j = N → 1 ≤ p → N^(4*p) ≤ R → ∃ f, Setup ν α C K U A T R j J f := by
  filter_upwards [a.eventual_resolution hh hf,eventually_ge_atTop K,
    eventually_threshold a.pos hh A T,eventually_local a.pos C K U,
    (tendsto_rpow_atTop (epsilon_pos a.pos)).eventually_ge_atTop 8,eventually_ge_atTop 343]
    with N h₁ h₂ h₃ h₄ h₅ h₆ R j p he hp hr
  subst N
  have h := h₁ (2^j) (one_le_pow₀ one_le_two)
  obtain ⟨f,s⟩ := h.profile.stop
  have hm := h.inner_room hp (ratio_eq R j).symm hr h₂
  rw [Nat.cast_pow,Nat.cast_two] at hm
  exact ⟨f,⟨h,s,hm,h₃,h₄,h₅,h₆⟩⟩

/-- For a moving shell, the same thresholds work on the whole
prescribed precision interval and on every enlargement of the box. -/
theorem Growth.shell (a : Growth ν α C) (hh : 0 < step J) (hf : step J ≤ epsilon α)
    (K U A T : ℝ) (hp : 1 ≤ p) :
    ∃ l : ℕ, ∀ᶠ u : ℝ in atTop, ∀ᶠ B : ℕ in atTop, ∀ R : ℕ, B ≤ R →
      ∀ L : ℝ, u ≤ L → L ≤ u^3 → ∃ j f, Selected ν α C L R j ∧
        ratio R j ≤ u^l ∧ ratio R j ^ (4*p) ≤ B ∧ Setup ν α C K U A T R j J f := by
  obtain ⟨l,hl⟩ := a.interval (4*p)
  obtain ⟨v,hv⟩ := eventually_atTop.mp (a.setup hh hf K U A T)
  refine ⟨l,?_⟩
  filter_upwards [hl,eventually_ge_atTop v] with u hu hu'
  filter_upwards [hu] with B hb R hR L ht ht'
  obtain ⟨j,hj,hr,hp'⟩ := hb R hR L ht ht'
  obtain ⟨f,hf'⟩ := hv _ ((hu'.trans ht).trans hj.lower) R j p rfl hp
    (hp'.trans (Nat.cast_le.mpr hR))
  exact ⟨j,f,hj,hr,hp',hf'⟩

namespace Setup

variable (s : Setup ν α C K U A T R j J f)
include s

theorem bounds :
    ratio R j ^ α ≤ precision α ν R (2^j) ∧ precision α ν R (2^j) ≤ ratio R j := by
  rw [precision_dyadic s.resolution.growth.free α s.resolution.large]
  exact ⟨Real.rpow_le_rpow_of_exponent_le s.resolution.large.le s.stop.m_bound.1,
    Real.rpow_le_self_of_one_le s.resolution.large.le s.stop.m_bound.2⟩

theorem panel (hp : 2 ≤ p) {w : ℝ} (hw : w ≤ 8 * precision α ν R (2^j)) :
    w ≤ ratio R j ^ p ∧ w / boxSum ν R ≤ whitePrice ν α R (2^j) := by
  have hn := s.resolution.large.le
  have hh : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hR := outer_pos hh (ratio_eq R j).symm hn
  have ht := precision_pos s.resolution.growth.free α hh hR
  refine ⟨hw.trans ?_,?_⟩
  · refine le_trans ?_ (pow_le_pow_right₀ hn hp)
    rw [sq]
    exact mul_le_mul (by linarith only [s.large]) s.bounds.2 ht.le (zero_le_one.trans hn)
  · rw [whitePrice,← ratio_eq]
    exact div_le_div_of_nonneg_right
      (hw.trans (mul_le_mul_of_nonneg_right s.spare ht.le)) (boxSum_pos s.resolution.growth.free _).le

end Setup

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
