module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Work.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Work.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounds on the radial and endpoint terms at each fixed angular band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Work

variable {V W : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ}

/-- Bounds on individual fixed bands before summing their work. -/
def Controlled (V : ℕ → ℝ → ℝ → ℝ) (G : ℕ → ℝ → ℝ)
    (W : ℕ → ℝ → ℝ → ℝ) (a : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∀ᶠ t in atTop, |frame V a t k| ≤ C ∧
    |radial G a t k| ≤ C ∧ Real.pi * mass a (edge W a t k) ≤ C

private theorem frame_bound {a k : ℕ} {t C : ℝ}
    (hv : ∀ x ∈ band a, |edge V a t k x| ≤ C) :
    |frame V a t k| ≤ 4 * (C * |(a : ℝ) - -(a : ℝ)|) + 4 * C := by
  have ha : -(a : ℝ) ≤ a := (neg_nonpos.mpr (Nat.cast_nonneg a)).trans (Nat.cast_nonneg a)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -(a : ℝ)) (b := (a : ℝ)) (f := edge V a t k) (C := C) (by
      rw [uIoc_of_le ha]
      exact fun s hs => (Real.norm_eq_abs _).le.trans (hv _ (Ioc_subset_Icc_self hs)))
  rw [Real.norm_eq_abs] at hi
  obtain ⟨hl, hu⟩ := abs_le.mp hi
  obtain ⟨hl₁, hu₁⟩ := abs_le.mp (hv _ ⟨le_rfl, ha⟩)
  obtain ⟨hl₂, hu₂⟩ := abs_le.mp (hv _ ⟨ha, le_rfl⟩)
  unfold frame
  exact abs_le.mpr ⟨by linarith only [hl, hl₁, hl₂], by linarith only [hu, hu₁, hu₂]⟩

theorem Directed.controlled (hw : Directed W) (h : Variation V G W)
    (ho : ∀ k u, G 0 u ≤ G k u) (hn : First G) (hb : CompactBound V)
    (a : ℕ) : Controlled V G W a := by
  obtain ⟨C, hC, hc⟩ := hb a
  obtain ⟨D, hd⟩ := hn (2 * a) (by positivity)
  let F := 4 * (C * |(a : ℝ) - -(a : ℝ)|) + 4 * C
  let R := Real.pi / 2 * |D|
  have hF : 0 ≤ F := by unfold F; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have ha : -(a : ℝ) ≤ a := (neg_nonpos.mpr (Nat.cast_nonneg a)).trans (Nat.cast_nonneg a)
  refine ⟨F + R + 2 * C, by positivity, fun k => ?_⟩
  filter_upwards [hc k, (tendsto_atTop_add_const_right atTop (a : ℝ)
    tendsto_id).eventually hd] with t ht hD
  have hv (x : ℝ) (hx : x ∈ band a) : |edge V a t k x| ≤ C :=
    ht x hx _ ⟨le_rfl, ha⟩
  have hf : |frame V a t k| ≤ F := frame_bound hv
  have hl : -radial G a t k ≤ R := (radial_lower h ho a t k).trans
    (mul_le_mul_of_nonneg_left (hD.trans (le_abs_self _)) (half_pos Real.pi_pos).le)
  have hp : 0 ≤ Real.pi * mass a (edge W a t k) :=
    mul_nonneg Real.pi_pos.le (integral_nonneg fun _ => abs_nonneg _)
  have hu := (abs_le.mp (hv _ ⟨ha, le_rfl⟩)).2
  have hv' := (abs_le.mp (hv _ ⟨le_rfl, ha⟩)).1
  have he := hw.balance h a t k
  refine ⟨by linarith only [hf, hR, hC], abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith only [hl, hF, hC]
  · linarith only [he, hu, hv', hp, hR, hF]
  · linarith only [he, hu, hv', hl, hF]

end Work

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
