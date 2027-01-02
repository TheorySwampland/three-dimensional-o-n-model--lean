module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Hold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Gap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Read the target coefficient at all tested radii, and keep control of every column of the actual system for use in a second comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset Network Critical
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}
    {K j k h i n : ℕ} {a δ P C : ℝ}
open TreeJet (late later_iff late_high)

variable {X : Type} [NormedAddCommGroup X] {l : Filter ℕ} {T : ℕ → ℕ}
    {Y : ℕ → X → X → Field κ} {M ε : ℝ}

theorem Holding.report (h : Holding l T Y F K k a) (he : a*((k:ℝ)+1) < ε) :
    ∀ᶠ z in late l T, ∀ i, 4*i ≤ z.2 → ∀ c x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      |Y z.1 x y z.2 i c k| ≤ exp (ε*z.2) := by
  obtain ⟨C,hC,h₀⟩ := h
  filter_upwards [h₀,late_high.eventually (enlarge he C),late_high.eventually (inside F K)]
    with z hv ht hu i hi c x hx y hy
  exact (peak_bound (Y z.1 x y) (hu i hi).1 c le_rfl a).trans
    ((mul_le_mul_of_nonneg_right (hv x hx y hy) (level_pos ..).le).trans ht)

theorem level_order (ha : 0 ≤ a) (hh : h ≤ k) (j : ℕ) :
    level a j h ≤ level a j k := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.mpr hh) le_rfl) ha) (Nat.cast_nonneg _)

variable {Ω C₀ : Type} [Fintype Ω] [Fintype C₀]
    {S : C₀ → Relay.System Ω κ} {B R : ℝ} {U : C₀ → Ω → WordJet.Direction}
    {p : Field κ} {u : C₀}

theorem Cut.field (hc : Cut F K j i n) (ha : 0 < a)
    (hp : peak p F K k a j ≤ C) (he : 2*(C+1)*level a j k ≤ exp (ε*j))
    (hm : Ledger S B R U (p j) (p (j-1)) (rung F i n) j k a)
    {q : ℕ} (hq : q < n) (c : κ) (hh : h ≤ k) :
    |PowerSeries.coeff h ((S u).column B R (U u) q c)| ≤ exp (ε*j) := by
  have hv := hc.paid ha hm hh
  have hC := (peak_nonneg p F K k a j).trans hp
  exact band_le (hv.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (add_le_add hp le_rfl) (by norm_num))
    (level_order ha.le hh j) (level_pos ..).le (by positivity)).trans he)) ⟨q,by omega⟩ u c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
