module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Envelope.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Taking the second arm to infinity at fixed radius

The tip and slit tests can depend on an arbitrary ambient budget.
Their coefficients can be chosen before taking the radius large.
The bound on bounded radii does not depend on this budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump
open Window.Pulse Arm Arm.Slot Arm.Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C d M K l e r η : ℝ} {v : ℝ → ℝ}

theorem width (hK : 0 < K) (hη : 0 < η) (hl : 0 < l) :
    ∃ s : ℝ, 0 < s ∧ s ≤ l ∧ K * √s ≤ η := by
  let s := min l ((η/K)^2)
  refine ⟨s,by unfold s; positivity,min_le_left ..,?_⟩
  rw [← le_div_iff₀' hK]
  exact sqrt_le_iff.mpr ⟨by positivity,min_le_right ..⟩

theorem arm (h : Tube.Box S Λ R) (ht : TranslationInvariant S)
    (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound Λ R ω C d)
    (hl : 0 < l) (hu : l ≤ 1/2) (he : 0 < e) (he' : e ≤ l)
    (hr : 0 < r) (hd : d ≤ e*r) :
    excess S r (8*r) ≤ C*(14+4+2*4/e) +
      (west S r l + east S r l + middle S r l e) := by
  have hs := h.entropy ht
  refine (Envelope.arm_le hs hr).trans ?_
  have hv : 0 ≤ (4:ℝ)^2*r := by positivity
  apply le_of_tendsto ((tendsto_contact hs.submod ht hs.nonneg r hv).comp
    (tendsto_id.atTop_mul_const hr))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with w hw'
  have hp := (abs_le.mp (local_error hs.submod h.exterior hr hl
    (show 2*l ≤ (4:ℝ)^2 by linarith only [hu]) (show 2*l ≤ w by linarith only [hu,hw']) e)).2
  have hj := trial_bound hs h hw hc le_rfl he (he'.trans (hu.trans (by norm_num)))
    he' hr hd (zero_le_one.trans hw')
  change contact S r ((4:ℝ)^2*r) (w*r) ≤ _
  exact (sub_le_iff_le_add'.mp hp).trans (add_le_add hj le_rfl)

theorem absorb (h : Tube.Box S Λ R) (ht : TranslationInvariant S)
    (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound Λ R ω C d)
    (hv : ∀ r > (0:ℝ), 0 ≤ v r)
    (hp : ∀ η > (0:ℝ), ∃ l ∈ Ioc (0:ℝ) (1/2),
      ∀ᶠ r in atTop, west S r l + east S r l ≤ η*(1+v r))
    (hm : ∀ l ∈ Ioc (0:ℝ) (1/2), ∀ η > (0:ℝ), ∃ e ∈ Ioo (0:ℝ) l,
      ∀ᶠ r in atTop, middle S r l e ≤ η*(1+v r)) : Absorbed S v := by
  intro δ hδ
  obtain ⟨l,hl,hh⟩ := hp (δ/2) (half_pos hδ)
  obtain ⟨e,he,hm'⟩ := hm l hl (δ/2) (half_pos hδ)
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((hh.and hm').and
    ((tendsto_id.const_mul_atTop he.1).eventually_ge_atTop d))
  have hs := h.entropy ht
  have hb := h.positive {0}
  refine ⟨max (16*S {0}*T^2) (C*(14+4+2*4/e)+δ),le_max_of_le_left (by positivity),?_⟩
  intro r hr
  rcases le_total r T with hr' | hr'
  · exact (Envelope.initial hs T r ⟨hr,hr'⟩).trans
      ((le_max_left ..).trans (le_add_of_nonneg_right (mul_nonneg hδ.le (hv r hr))))
  obtain ⟨⟨h₁,h₂⟩,hd⟩ := hT r hr'
  exact (arm h ht hc hw hl.1 hl.2 he.1 he.2.le hr hd).trans
    (le_trans (by linarith only [h₁,h₂] : _ ≤ C*(14+4+2*4/e)+δ + δ*v r)
      (add_le_add (le_max_right ..) le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
