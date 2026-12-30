module

public import ONModel3D.Definition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Green
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Absolutely summable functions on the cubic lattice. Zero total sum
and nonnegative sums over the planes of one direction make every plane
sum vanish. Then functions of one coordinate are orthogonal to it. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset
open scoped Topology

/-- The lattice plane where one coordinate has a fixed value. -/
abbrev plane (j : Fin 3) (h : ℤ) : Set Site := {e | e j = h}

private theorem summable_line {r : ℝ} (hr : 1 < r) :
    Summable fun n : ℤ => (1 + |(n:ℝ)|)^(-r) := by
  have h : Summable fun n : ℕ => (1 + (n:ℝ))^(-r) := by
    have h₁ := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (neg_lt_neg hr))
    refine h₁.congr fun n => ?_
    push_cast
    rw [add_comm]
  refine Summable.of_nat_of_neg ?_ ?_
  · exact h.congr fun n => by simp
  · exact h.congr fun n => by simp

/-- Powers of the distance above the dimension are summable. -/
theorem summable_power {r : ℝ} (hr : 3 < r) : Summable fun e : Site => (1 + ‖e‖)^(-r) := by
  have h := summable_line (r := r/3) (by linarith only [hr])
  have hn (n : ℤ) : 0 ≤ (1 + |(n:ℝ)|)^(-(r/3)) := Real.rpow_nonneg (by positivity) _
  have h₁ := (h.mul_of_nonneg h hn hn).mul_of_nonneg h (fun x => mul_nonneg (hn _) (hn _)) hn
  let φ : Site → (ℤ × ℤ) × ℤ := fun e => ((e 0,e 1),e 2)
  have hφ : Function.Injective φ := fun a b hh => by
    simp only [φ,Prod.mk.injEq] at hh
    funext i
    fin_cases i
    · exact hh.1.1
    · exact hh.1.2
    · exact hh.2
  refine Summable.of_nonneg_of_le (fun e => Real.rpow_nonneg (by positivity) _) (fun e => ?_)
    (h₁.comp_injective hφ)
  have hj (j : Fin 3) : (1 + ‖e‖)^(-(r/3)) ≤ (1 + |(e j:ℝ)|)^(-(r/3)) := by
    have h₂ := norm_le_pi_norm e j
    rw [Int.norm_eq_abs] at h₂
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [h₂]) (by linarith only [hr])
  have h₀ : 0 ≤ (1 + ‖e‖)^(-(r/3)) := Real.rpow_nonneg (by positivity) _
  have h₃ : (1 + ‖e‖)^(-r) = (1 + ‖e‖)^(-(r/3)) * (1 + ‖e‖)^(-(r/3)) * (1 + ‖e‖)^(-(r/3)) := by
    rw [← Real.rpow_add (by positivity),← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [h₃]
  exact mul_le_mul (mul_le_mul (hj 0) (hj 1) h₀ (hn _)) (hj 2) h₀ (mul_nonneg (hn _) (hn _))

theorem summable_decay {C : Site → ℝ} {A r : ℝ} (hr : 3 < r)
    (hC : ∀ e, |C e| ≤ A*(1 + ‖e‖)^(-r)) : Summable C :=
  Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hC
    ((summable_power hr).mul_left A))

/-- A bounded function of one coordinate does not see a function
without plane sums. -/
theorem plane_orthogonal {C : Site → ℝ} (hC : Summable C) {j : Fin 3}
    (h : ∀ t, ∑' e : ↥(plane j t), C e.val = 0) {f : ℤ → ℝ} {B : ℝ} (hf : ∀ t, |f t| ≤ B) :
    Summable (fun e : Site => f (e j) * C e) ∧ ∑' e : Site, f (e j) * C e = 0 := by
  have hs : Summable fun e : Site => f (e j) * C e := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e => ?_)
      (hC.abs.mul_left B))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
  refine ⟨hs,(hs.hasSum.tsum_fiberwise fun e : Site => e j).unique ?_⟩
  have h₁ (t : ℤ) : ∑' e : ↥((fun e : Site => e j) ⁻¹' {t}), f (e.val j) * C e.val = 0 := by
    have h₂ : ∑' e : ↥((fun e : Site => e j) ⁻¹' {t}), f (e.val j) * C e.val =
        ∑' e : ↥((fun e : Site => e j) ⁻¹' {t}), f t * C e.val :=
      tsum_congr fun e => by rw [show e.val j = t from e.property]
    rw [h₂,tsum_mul_left]
    exact mul_eq_zero_of_right _ (h t)
  simp only [h₁]
  exact hasSum_zero

/-- Nonnegative plane sums of zero total vanish. -/
theorem plane_zero {C : Site → ℝ} (hC : Summable C) (h₀ : ∑' e, C e = 0) {j : Fin 3}
    (h : ∀ t, 0 ≤ ∑' e : ↥(plane j t), C e.val) (t : ℤ) : ∑' e : ↥(plane j t), C e.val = 0 := by
  have h₁ := hC.hasSum.tsum_fiberwise fun e : Site => e j
  rw [h₀] at h₁
  exact congrFun ((hasSum_zero_iff_of_nonneg h).mp h₁) t

/-- Sums over large cubes which decay give zero total sum. -/
theorem total_zero {C : Site → ℝ} (hC : Summable C) {A r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ l : ℕ in atTop, |∑ e ∈ box l, C e| ≤ A*(l:ℝ)^(-r)) : ∑' e, C e = 0 := by
  have h₁ : Tendsto (fun l : ℕ => ∑ e ∈ box l, C e) atTop (𝓝 (∑' e, C e)) :=
    hC.hasSum.comp StatisticalMechanics.PhaseDiagram.Decay.Radial.tendsto_box
  have h₂ : Tendsto (fun l : ℕ => A*(l:ℝ)^(-r)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop).const_mul A
  exact tendsto_nhds_unique h₁ (squeeze_zero_norm' h h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
