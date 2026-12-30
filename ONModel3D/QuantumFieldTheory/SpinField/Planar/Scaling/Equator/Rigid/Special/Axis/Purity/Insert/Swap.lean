module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Slot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For a reading beyond a coordinate plane, the two orders of insertion
differ by at most a wall prediction of a small translation and the cost of
evolving through twice the intervening time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Stress.Fixed (prediction)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

/-- Two wall predictions for a translation by the physical time s. -/
def Point.Moving {ρ : ℝ} (X : Point U t ρ) (s δ Q₁ Q₂ : ℝ) : Prop :=
  ∀ᶠ i in U, let n := 2 * count t s i
    let R := ⌊δ * Real.exp (t i)⌋₊
    prediction (below (X.read i) n - above (X.read i) n) R ≤ Q₁ ∧
    prediction (above (X.read i) n) R ≤ Q₂

local notation "heat" => fun x : ℝ => time hν (nested_le U hW) ht ((x:ℂ)*Complex.I)

/-- Cost of interchanging the order of the two insertions on the physical space. -/
theorem swap_bound (hB : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ a s c δ L K Q₁ Q₂ : ℝ) (X : Point U t ρ)
      (j : Fin 2) (side : Bool) (D : Set ℂ) (P : Patch) (Y : operators Wave.Layer),
      0 ≤ ρ → 32*ρ < s → ρ+s < δ → 64*δ < a → 64*δ < c → 16*δ < L → 0 < K → 0 ≤ Q₁ → 0 ≤ Q₂ →
      X.Moving s δ Q₁ Q₂ → Beyond L D j side → InRect (nested U W) t D P →
      Wave.On (nested U W) P Y → (∀ p, ‖Y.val p‖ ≤ K) →
      ‖X.op hν hW ht (a+s) s * observe hν (nested_le U hW) ht Y * (heat) c -
        (heat) a * observe hν (nested_le U hW) ht Y * X.op hν hW ht s (s+c)‖ ≤
          C*K*(Q₁ + (5*s/a + 5*s/c)*Q₂) := by
  obtain ⟨C,hC,h⟩ := order_bound hν hB hW
  refine ⟨C,hC,?_⟩
  intro ρ a s c δ L K Q₁ Q₂ X j side D P Y hρ hs hδ ha hc hL hK h₁ h₂ hX hD hP hY hYK
  have hs₀ : 0 < s := by linarith only [hs,hρ]
  have hδ₀ : 0 ≤ δ := by linarith only [hs₀,hρ,hδ]
  have ha₀ : 0 < a := by linarith only [ha,hδ₀]
  have hc₀ : 0 < c := by linarith only [hc,hδ₀]
  have hs₁ : 16*ρ < s := by linarith only [hs,hρ]
  have ha₁ : 16*ρ < a+s := by linarith only [ha₀,hs₁]
  have hc₁ : 16*ρ < s+c := by linarith only [hc₀,hs₁]
  have hT := (X.tame hν hB ht hρ ha₁ hs₁).mul (lattice_tame (W := W) Y)
  have hS := (lattice_tame (W := W) Y).mul (X.tame hν hB ht hρ hs₁ hc₁)
  have hT' := hT.mul (tame_step hν (count t c))
  have hS' := (tame_step hν (count t a)).mul hS
  rw [mul_assoc ((heat) a),← X.op_observe hν hW ht hB hρ ha₁ hs hP.framed hY,
    ← X.observe_op hν hW ht hB hρ hs hc₁ hP.framed hY,
    ← limit_heat hν hW ht hT hc₀,← heat_limit hν hW ht hS ha₀,← limit_sub hν hW ht hT' hS']
  refine limit_norm hν hW ht (by positivity) ?_
  filter_upwards [X.gap ht hρ (show ρ < s by linarith only [hs,hρ]) 3,X.size,
    rows_beyond hW hD hP hY,count_ratio ht hs₀ ha₀,count_ratio ht hs₀ hc₀,hX]
    with i hi hi' hb hra hrc hq
  obtain ⟨B,hYB,hB'⟩ := hb
  obtain ⟨hu,hu'⟩ := count_add_bounds (t := t) ha₀.le hs₀.le i
  obtain ⟨hv,hv'⟩ := count_add_bounds (t := t) hs₀.le hc₀.le i
  have hcost := h _ _ _ _ _ _ _ j.succ (front t L side i) side hi (X.gap_inside hs₀.le hδ i hi')
    (wall_outer t hδ₀ ha i) (wall_outer t hδ₀ hc i) hu hu' hv hv' (Fin.succ_ne_zero j)
    (wall_front t hδ₀ hL side i) (X.read i) (X.bounded i) (X.depends i) i B Y K hK hYB hYK hB'
  rw [← mul_assoc (sandwich hν (X.bounded i) _ _) (Edge.rowWeak ν W i Y)] at hcost
  refine hcost.trans (mul_le_mul_of_nonneg_left (add_le_add hq.1 ?_) (by positivity))
  refine mul_le_mul (add_le_add hra hrc) hq.2 ?_ (by positivity)
  rw [Stress.Fixed.Construction.prediction_wall (above_bounded (X.bounded i) _).1]
  exact integral_nonneg fun _ => abs_nonneg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
