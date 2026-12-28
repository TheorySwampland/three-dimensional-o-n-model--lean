module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Energy.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Energy calibration in a local free graph. First choose the
number of probes, then place their separated small windows. The
normalization is verified solely in the full state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Energy

open MeasureTheory StatisticalMechanics Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Scaling.Equator.Window.Prediction (gap)
open Stress.Fixed.Construction.Signal (variance)

variable {ν : State} {α C K A B ε : ℝ}

theorem concentration (r : Rates ν K A B) (g : Growth ν α C) (ht : Current.BoundedTwist)
    (V : ℝ) (he : 0 < ε) :
    ∃ N U : ℕ, 1 ≤ N ∧ 1 ≤ U ∧ ∀ {I : Type} [Fintype I] {π : State}
      {o : I → Site} {w : I → Site → ℝ} {u l : ℕ},
      N ≤ Fintype.card I → U ≤ u → 1 ≤ l →
      (∀ i, FreeExterior π (move (o i) (box (128*(u*l))))) →
      (∀ i j, i ≠ j → 2*(u*l)+1 < gap (o i) (o j)) →
      (∀ i, variance ν (box l) (w i) ≤ V) →
      (∀ i j, ((∫ σ, reading (o i) l (w i) j σ ^ 2 ∂ν.toMeasure) - 1)^2 ≤ ε/12) →
      (∫ σ, (measure (fun i => reading (o i) l (w i)) σ - 1)^2 ∂π.toMeasure) ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(2*bound V+2)/ε)
  have hp := bound_pos V
  have hn : 1 ≤ N := Nat.cast_pos.mp (lt_trans (by positivity) hN)
  obtain ⟨U,hU⟩ := eventually_atTop.1
    ((eventually_ge_atTop 1).and (estimate r g ht V (half_pos he)))
  refine ⟨N,U,hn,(hU U le_rfl).1,?_⟩
  intro I _ π o w u l hI hu hl hπ hs hw hz
  have hi := hn.trans hI
  have : Nonempty I := Fintype.card_pos_iff.mp hi
  have hc : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr hi
  have hcost : ε/2 + (2*bound V + 2)/(Fintype.card I:ℝ) ≤ ε := by
    have hh := hN.trans_le (Nat.cast_le.mpr hI)
    rw [div_lt_iff₀ he] at hh
    rw [← le_sub_iff_add_le',div_le_iff₀ hc]
    linarith only [hh]
  obtain ⟨hu',he'⟩ := hU u hu
  have h (i : I) (j : Fin 2) := he' hl (hπ i) (hw i)
    (show ((∫ σ, reading (o i) l (w i) j σ ^ 2 ∂ν.toMeasure) - 1)^2 ≤ ε/2/6 from
      (hz i j).trans_eq (by ring))
  refine (measure_bound (fun i j => continuous_reading (o i) l (w i) j) (half_pos he).le
    (fun i j => (h i j).2.1) ?_).trans hcost
  intro i i' hii j
  exact (le_abs_self _).trans (pair (hs i i' hii) (h i j).1 (h i' j).1
    (continuous_fluctuation _ _ _ _) (continuous_fluctuation _ _ _ _)
    (fluctuation_support _ _ _ _ hu') (fluctuation_support _ _ _ _ hu')
    (h i j).2.2 (h i' j).2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Energy
end
