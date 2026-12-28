module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Movement
import Mathlib.Tactic

/-! Both first absolute moments are bounded by the same deterministic bias and an inverse-width remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Filter
open scoped Topology
open FixedCenter.Large (prismMap)
open Shape (widths width_pos)
open Excess (lower)
open PhaseDiagram (torusMean)

variable {N L : ℕ+} {β ρ m δ C V d : ℝ} {r : ℕ} [NeZero r]

theorem error_shift {T : Type} [Fintype T] {μ : Measure (PhaseDiagram.PeriodicConfig N T)}
    [IsProbabilityMeasure μ] {a t : ℝ} (h : (∫ σ, |square σ - a| ∂μ) ≤ t) :
    Shape.radialError μ m ≤ t + |a - m^2| := by
  have hi : Integrable (fun σ => |square σ - a|) μ :=
    ((continuous_square N T).sub continuous_const).abs
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (hi.fun_add (integrable_const |a - m^2|)) (.of_forall fun σ => abs_sub_le _ _ _)).trans ?_
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
  exact add_le_add h le_rfl

def offset (N L : ℕ+) (β ρ m δ : ℝ) (r : ℕ) [NeZero r] :=
  |center N β (prismMap (r * L.val) L.val) (exposure ρ m δ r L) - m^2|

theorem Control.errors (h : Control N β r) (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hρ : 0 < ρ) (hm : 0 < spontaneousMagnetization N β) (hδ : 0 < δ) (hd : δ < 1)
    (hb : Bias N β ρ (spontaneousMagnetization N β) δ r) :
    let m := spontaneousMagnetization N β
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ L in widths,
      Shape.radialError (Periodic.law N L β (r * L.val)) m ≤
        A / L.val + offset N L β ρ m δ r ∧
      Shape.errorAt N L β ρ m r (lower δ L) ≤ A / L.val + offset N L β ρ m δ r := by

  intro m
  obtain ⟨C,V,hC,hV,hs⟩ := h
  obtain ⟨D,hD,hu⟩ := move hρ hm hδ hd hb hC V hs
  have hl := cap_limit hm hδ hd hb hu
  let d := 1 / (6*C)
  have hpos : 0 < d := by unfold d; positivity
  let A := 2*(V+V^2) + 1 + D + V
  refine ⟨A, by unfold A; positivity, ?_⟩
  filter_upwards [hu, hs, placement r hρ hm hδ hd hC V,
    hl.eventually_const_lt (half_lt_self hm), Metric.tendsto_nhds.mp hl d hpos,
    exceptional r hN hβ hpos] with L h1 h2 h3 h4 h5 h6
  obtain ⟨hK,hk,hH,hm',hv⟩ := h3
  have h7 : cap C L * (3*d) ≤ Real.log L.val / 2 := by
    unfold cap d
    exact le_of_eq (by field_simp; ring)
  rw [Real.dist_eq] at h5
  let p := prismMap (r*L.val) L.val
  let K := cap C L
  let H := exposure ρ m δ r L
  have hu0 := down_abs N β p hK hm' (width_pos L) hV.le hv
    (h2 K ⟨le_rfl,hk.trans hH⟩) h4.le hpos h7 h5.le
  have hu1 := first_le N β p H (div_nonneg hV.le (width_pos L).le) (h2 H ⟨hk,hH⟩)

  constructor
  · have hh : Shape.radialError (law N β p 0) m ≤
        2*(V+V^2)/L.val + 1/L.val + |center N β p K - m^2| :=
      error_shift (hu0.trans (add_le_add le_rfl h6))
    rw [law_zero] at hh
    refine hh.trans (le_trans (add_le_add le_rfl (abs_sub_le _ (center N β p H) _)) ?_)
    have he : 2*(V+V^2)/(L.val:ℝ) + 1/L.val + D/L.val ≤ A/L.val := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hV.le) (width_pos L).le
    rw [← add_assoc]
    exact add_le_add ((add_le_add le_rfl h1).trans he) le_rfl
  · have hh : Shape.radialError (law N β p H) m ≤ V / L.val + offset N L β ρ m δ r :=
      error_shift hu1
    unfold p H at hh
    rw [exposure_law] at hh
    exact hh.trans (add_le_add (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (width_pos L).le) le_rfl)


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
