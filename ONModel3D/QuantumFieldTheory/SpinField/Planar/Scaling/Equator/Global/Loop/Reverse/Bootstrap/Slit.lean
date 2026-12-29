module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Opening the column after fixing its endpoint depth

The two endpoints of the prior use the same measured step price
as the final tangential cuts. Their depth can be chosen arbitrarily
small before narrowing the measured column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump
open Window.Pulse Arm.Slot Arm.Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C D M l x t : ℝ} {v : ℝ → ℝ}

def cost (C M D : ℝ) := 1000000*C + 1000000*M*D^2

theorem price (hc : 0 ≤ M) (ht : 0 ≤ t) (x C D : ℝ) :
    (1000000*(C*(1+t)) + 1000000*M*D^2)*√x ≤ cost C M D * √x * (1+t) := by
  unfold cost
  linarith only [show 0 ≤ M*D^2*t*√x by positivity]

theorem Small.slit (hj : Small S C D v) (h : Tube.Box S Λ R) (ht : TranslationInvariant S)
    (hn : Arm.Opening.Narrow Λ R) (hc : 0 < C) (hd : 0 < D)
    (hv : ∀ r > (0:ℝ), 0 ≤ v r) :
    ∀ l ∈ Ioc (0:ℝ) (1/2), ∀ η > (0:ℝ), ∃ e ∈ Ioo (0:ℝ) l,
      ∀ᶠ r in atTop, middle S r l e ≤ η*(1+v r) := by
  intro l hl η hη
  have hb := h.positive {0}
  have hk : 0 < cost C (S {0}) D := by unfold cost; positivity
  have hl' := hl.1
  obtain ⟨s,hs,hu,hp⟩ := width hk (half_pos hη)
    (by positivity : (0:ℝ) < min (1/16000000) (l/7))
  obtain ⟨hu',hu''⟩ := le_min_iff.mp hu
  have h₀ : 7*s ≤ l := by linarith only [hu'']
  have hx : s^2/4 ≤ 1/8 := by nlinarith only [hs,hu']
  have hy : s^2/4 ≤ l := by nlinarith only [hs,hu',h₀]
  have hn' : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo 0 (min l (s^2/4/8)) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨e,he,hm⟩ := (hn'.and
    (hn (s^2/4) (by positivity) hx (η/4) (by positivity))).exists
  refine ⟨e,⟨he.1,(lt_min_iff.mp he.2).1⟩,?_⟩
  filter_upwards [hm,eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop hs).eventually_ge_atTop D] with r hr hpos hw
  have hv' := hv r hpos
  have hb' := prior_cost hpos hs hu' h₀ (by positivity : 0 < C*(1+v r)) hd hw
    (hj r hpos) (h.entropy ht) h.exterior e
  have ha := Arm.Opening.middle_le h hpos hy hl.2 (lt_min_iff.mp he.2).2.le hr
  have hg := hb'.trans ((price hb hv' s C D).trans
    (mul_le_mul_of_nonneg_right hp (by positivity)))
  exact ha.trans ((add_le_add hg le_rfl).trans (by linarith only [mul_nonneg hη.le hv']))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
