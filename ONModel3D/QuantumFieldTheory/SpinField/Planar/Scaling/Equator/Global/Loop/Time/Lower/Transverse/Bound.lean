module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Transverse.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Norm and imaginary-part estimates for averages on a short interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Transverse

open Set Filter Complex
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Diamond.Domain
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : Flow (Motion H)} {D : TubeAxis H}
    (ha : ∀ (t : ℝ) (x : H), D.act t x = V t x)
    {x y : H}

open MeasureTheory intervalIntegral
variable [CompleteSpace H] {ε τ : ℝ}

include ha

theorem packet_near (hτ : 0 < τ) (h : ∀ t ∈ Icc 0 τ, ‖V t x - y‖ ≤ ε) :
    ‖packet V x τ - τ • y‖ ≤ ε * τ := by
  have he : packet V x τ - τ • y = ∫ t in (0:ℝ)..τ, V t x - y := by
    rw [intervalIntegral.integral_sub ((real_cont ha x).intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,sub_zero]
    rfl
  rw [he]
  have hu : ∀ t ∈ uIoc 0 τ, ‖V t x - y‖ ≤ ε := by
    rw [uIoc_of_le hτ.le]
    exact fun t ht => h t (Ioc_subset_Icc_self ht)
  simpa only [sub_zero,abs_of_pos hτ] using norm_integral_le_of_norm_le_const hu

theorem packet_form (hτ : 0 < τ)
    (h : ∀ t : ℝ, |t| ≤ τ → |(inner ℂ x (V t y)).im| ≤ ε) :
    |(inner ℂ (packet V x τ) (V τ y - y)).im| ≤ 2*ε*τ := by
  let L : H →L[ℝ] ℝ := imCLM.comp ((innerSL ℂ (V τ y - y)).restrictScalars ℝ)
  have hu (s : ℝ) (hs : s ∈ uIoc 0 τ) : ‖L (V s x)‖ ≤ 2*ε := by
    rw [uIoc_of_le hτ.le] at hs
    change ‖(inner ℂ (V τ y - y) (V s x)).im‖ ≤ _
    have hv (t : ℝ) : inner ℂ (V s x) (V t y) = inner ℂ x (V (t-s) y) := by
      rw [← (V s).inner_map_map x]
      change _ = inner ℂ (V s x) ((V s * V (t-s)) y)
      rw [← V.add,add_sub_cancel]
    have hw : inner ℂ (V s x) y = inner ℂ x (V (-s) y) := by
      simpa only [zero_sub,V.zero,show (1 : Motion H) y = y from rfl] using hv 0
    rw [Real.norm_eq_abs,← inner_conj_symm (V τ y - y) (V s x),conj_im,abs_neg,
      inner_sub_right,hv,hw,sub_im]
    refine (abs_sub _ _).trans ?_
    rw [two_mul]
    exact add_le_add (h _ (by rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]; exact sub_le_self _ hs.1.le))
      (h _ (by rw [abs_neg,abs_of_pos hs.1]; exact hs.2))
  have hb := norm_integral_le_of_norm_le_const (f := fun s => L (V s x)) hu
  rw [L.intervalIntegral_comp_comm ((real_cont ha x).intervalIntegrable _ _),
    sub_zero,abs_of_pos hτ] at hb
  rw [← inner_conj_symm (packet V x τ) (V τ y-y),conj_im,abs_neg,← Real.norm_eq_abs]
  exact hb

end Transverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
