module

public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Range
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Prism
import ONModel3D.StatisticalMechanics.Cylinder.Skew.Window
import Mathlib.Tactic

/-! The harmonic estimate on every translate of a block in the prism,
including the full enlarged range of total fields. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (stationary_fieldLaw)
open Cylinder.Sign (Space period)
open Resistance (wide)
open Typical (cube)

variable {N : ℕ+} {β : ℝ}

private theorem shifted {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    (j : Fin N) (β h q : ℝ) (p : Site →+ T) (n : ℕ) (i : T) :
    (Ghost.law N β p h).real
      {σ | (∑ v ∈ (cube n).image (fun u => i + p u), Q j (σ v)) ≤ q} =
    (Ghost.law N β p h).real {σ | (∑ v ∈ (cube n).image p, Q j (σ v)) ≤ q} := by
  let E := {σ : PeriodicConfig N T | (∑ v ∈ (cube n).image p, Q j (σ v)) ≤ q}
  have hm : MeasurableSet E := measurableSet_le
    (continuous_finsetSum _ fun v _ => (continuous_Q j).comp (continuous_apply v)).measurable
    measurable_const
  refine Eq.trans ?_ ((stationary_fieldLaw β p (0 : Fin N) h i).measureReal_preimage
    hm.nullMeasurableSet)
  apply congrArg (Ghost.law N β p h).real
  have hi : Function.Injective (fun v : T => i + v) := fun _ _ => add_left_cancel
  ext σ
  change ((∑ v ∈ (cube n).image ((fun y => i + y) ∘ p), Q j (σ v)) ≤ q) ↔
    ((∑ v ∈ (cube n).image p, Q j (σ (i+v))) ≤ q)
  rw [← Finset.image_image, Finset.sum_image hi.injOn]

theorem field_small (r : ℕ) [NeZero r] {t : ℝ} (ht : 0 < t) :
    ∀ᶠ L in Shape.widths, ∀ h : ℝ, h * Fintype.card (Space r L) ≤ wide L → h ≤ t := by
  filter_upwards [Skew.width_limit.eventually_ge_atTop (1/t)] with L hL h hh
  have hw : (1:ℝ) ≤ L.val := by exact_mod_cast L.pos
  have hr : (1:ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  apply le_of_mul_le_mul_right (hh.trans ?_) (by positivity)
  rw [wide, Shape.card_period]
  calc
    _ ≤ (L.val:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (.inr hw)) (Nat.cast_nonneg _)
    _ ≤ (L.val:ℝ)^2 * (L.val * t) := le_mul_of_one_le_right (by positivity) ((div_le_iff₀ ht).mp hL)
    _ = t * (L.val:ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hr) ht.le

theorem block (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    {j : Fin N} (hj : j ≠ 0) (r : ℕ) [NeZero r] :
    ∃ q C c : ℝ, 0 < q ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ L in Shape.widths,
      ∀ h : ℝ, 0 < h → h * Fintype.card (Space r L) ≤ wide L →
      ∀ n : ℕ, 0 < n → (n : ℝ) ≤ min (h * Fintype.card (Space r L)) (Real.sqrt L.val) →
      ∀ i, (Ghost.law N β (period r L) h).real
        {σ | (∑ v ∈ (cube n).image (fun u => i + period r L u), Q j (σ v)) ≤ q * (n : ℝ)^3} ≤
          C * Real.exp (-c * n) := by
  obtain ⟨q,C,c,t,hq,hC,hc,ht,hl⟩ := lower hN hβ hm hj r
  refine ⟨q,C,c,hq,hC,hc,?_⟩
  filter_upwards [hl.filter_mono Shape.widths_le, Shape.even, field_small r ht] with
    L hL he hs h hh hu n hn hw i
  let a : ℕ+ := ⟨r * L.val,Nat.mul_pos (NeZero.pos r) L.pos⟩
  have ha := Nat.le_mul_of_pos_left L.val (NeZero.pos r)
  have hr : Selected.Size r L a L L :=
    ⟨he.mul_left r,he,he,ha,le_rfl,le_rfl,le_rfl,ha,ha⟩
  rw [shifted]
  exact hL a L L hr h hh.le (hs h hu) n hn (le_min_iff.mp hw).2 (le_min_iff.mp hw).1

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic
