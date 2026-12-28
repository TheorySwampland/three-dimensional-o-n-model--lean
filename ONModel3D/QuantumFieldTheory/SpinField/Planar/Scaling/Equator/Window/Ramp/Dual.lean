module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Tail
import Mathlib.Tactic.Linarith

/-! The rectangular-record comparison for the actual product
Gaussian experiment. Enlarging a local constant to pay the terminal
wall does not change any scale, observation or public plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual

open Filter

variable {ν : Channel.State} {T : Table ν} {c : Site} {r : ℕ} {J : Finset Site}

def enlarge (d : Rate) : Rate :=
  { d with C := max d.C (72 * |betaChi|)
           constant := d.constant.trans (le_max_left _ _) }

theorem enlarge_step {d : Rate} (h : Step d T c r J) : Step (enlarge d) T c r J := by
  intro g n hn hr L R hl hu
  obtain ⟨Ω, inst, ⟨t⟩⟩ := h g n ⟨hn.large, hn.radius, hn.width⟩ hr L R hl hu
  have hc : d.C ≤ (enlarge d).C := le_max_left _ _
  have hd : 0 ≤ ratio r n ^ d.α := (show 0 ≤ (4:ℝ) by norm_num).trans hn.power
  have he : 0 ≤ Layer.cmi ν J g.P t.U := by
    rw [← T.exact_cost]
    exact T.ssa.cmi_nonneg_of_disjoint (truth_disjoint (g.middle_inner.mono_right t.inner))
  refine ⟨Ω, inst, ⟨⟨t.μ, t.U, t.Y, t.A, t.inner, t.free, t.support, t.plan, ?_,
    t.first, t.second, ?_, ?_⟩⟩⟩
  · exact t.budget.trans (mul_le_mul_of_nonneg_right hc hd)
  · exact t.design.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hc (sq_nonneg _)) (add_nonneg zero_le_one he))
  · exact t.bridge.trans (div_le_div_of_nonneg_right hc hd)

/-- The local comparison is required only on nonterminal gaps. -/
theorem panel_of_step (hν : IsFreeBoundaryState betaChi ν) {d : Rate}
    (h : Step d (table hν (susceptibility ν r)) c r J)
    (n : ℕ) (g : Gap c r J) (hn : Ready d r g.width (ratio r n)) :
    ∃ Y : Panel, Y.Fits g.band (ratio r n ^ (32 * d.p)) ∧
      g.error (table hν (susceptibility ν r)) Y ≤ (enlarge d).limit (ratio r n) ∧
      (ratio r n ^ (4 * d.p) ≤ r →
        g.fee (table hν (susceptibility ν r)) Y ≤ max d.C (72 * |betaChi|) * ratio r n ^ d.α) :=
  (enlarge_step h).panel hν (point_bound hν r (le_max_right _ _)) n g
    ⟨hn.large, hn.radius, hn.width⟩

theorem ramp (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ m : ℕ, ∃ d : Rate, ∀ᶠ r : ℕ in atTop,
      ∀ c : Site, ∀ K : Finset (Site × Site), K.card ≤ m →
        Step d (table hν (susceptibility ν r)) c r (K.biUnion Layer.rect)) :
    Layer.Ramp ν := by
  apply Window.Ramp.ramp hν
  intro m
  obtain ⟨d, hd⟩ := h m
  refine ⟨enlarge d, ?_⟩
  filter_upwards [hd] with r hr
  intro c K hk
  exact ⟨_, point_bound hν r (le_max_right _ _), enlarge_step (hr c K hk)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White
end
