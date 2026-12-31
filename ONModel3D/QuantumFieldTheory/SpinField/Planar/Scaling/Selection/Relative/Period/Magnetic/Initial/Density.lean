module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Price
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial graph density, multiplied by the local price,
has an exponential moment in the sum of the logarithmic depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Layout

open MeasureTheory Network Network.Flow Real Finset
open Network.Flow.Slot (Local price measurable_price price_pos)
open Packing (Points distance)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u q Δ σ : ℝ} {k : ℕ}
    (g : Layout F u q) (η : Wide) (f : Fin 2 → Point 2 → ℝ) (w : ℕ → ℝ)

def graph (y : Sample) : Local F u := g.diagram y.1.2 y.2

def height (y : Sample) : ℝ := max (g.depth y.2) 0

def density (Δ : ℝ) (y : Sample) : ℝ :=
  if Good q y.2 then
    (w y.1.1 / y.1.1.factorial * ∏ i, f (y.1.2 i) (y.2 i)) *
      (price F η.val (g.graph y).val * exp (Δ*g.height y))
  else 0

theorem measurable_graph : Measurable g.graph :=
  measurable_sample fun _ c => g.measurable_diagram c

theorem measurable_height : Measurable g.height :=
  measurable_sample fun k _ => (g.measurable_depth k).max measurable_const

theorem height_eq (c : Fin k → Fin 2) {x : Points k} (hx : Good q x) :
    g.height (draw c x) = g.depth x := max_eq_left (g.depth_nonneg hx)

theorem measurable_density (hf : ∀ i, Continuous (f i)) :
    Measurable (g.density η f w Δ) := by
  have hp := (measurable_price F η.val).comp (measurable_subtypeVal.comp g.measurable_graph)
  have hm := hp.mul ((g.measurable_height.const_mul Δ).exp)
  refine measurable_sample fun k c => ?_
  have hprod : Measurable (fun x : Points k => ∏ i, f (c i) (x i)) :=
    Finset.measurable_prod _ fun i _ => (hf _).measurable.comp (measurable_pi_apply i)
  exact Measurable.ite (measurable_good q k)
    ((hprod.const_mul (w k / k.factorial)).mul (hm.comp (measurable_draw c))) measurable_const

theorem window_bound (q : ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ B : ℝ, 0 < B ∧ ∀ i x, ‖x‖ ≤ q → |f i x| ≤ B := by
  choose C hC using fun i => (isCompact_closedBall (0 : Point 2) q).exists_bound_of_continuousOn
    (hf i).continuousOn
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro i x hx
  rw [← Real.norm_eq_abs]
  exact ((hC i x (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))).trans
    (hB (Set.mem_range_self i))).trans (le_max_right ..)

theorem density_bound {B : ℝ} (hB : 0 < B)
    (hf : ∀ i x, ‖x‖ ≤ q → |f i x| ≤ B) (hw : ∀ k, |w k| ≤ 1)
    (hs : Placement.loss F η.val ≤ σ) (ha : 0 ≤ Δ+2*σ)
    (c : Fin k → Fin 2) (x : Points k) :
    |g.density η f w Δ (draw c x)| * exp (σ*g.height (draw c x)) ≤
      exp η.val * ((B*g.priceBase η (Δ+2*σ) σ)^k / k.factorial) *
      ∏ i, distance x i ^ (-(Δ+2*σ)) := by
  have hd : 0 ≤ ∏ i, distance x i ^ (-(Δ+2*σ)) :=
    prod_nonneg fun i _ => rpow_nonneg (Packing.nearest_nonneg _ _ _ fun _ _ => dist_nonneg) _
  have hb := g.priceBase_pos η (Δ+2*σ) σ
  by_cases hx : Good q x
  · have hprod : |∏ i, f (c i) (x i)| ≤ B^k := by
      rw [← Real.norm_eq_abs,norm_prod]
      simpa only [Real.norm_eq_abs,prod_const,card_univ,Fintype.card_fin] using
        prod_le_prod₀ (s := univ) (fun i _ => abs_nonneg (f (c i) (x i)))
          (fun i _ => hf (c i) (x i) (hx i).1)
    have hw' : |w k / (k.factorial:ℝ) * ∏ i, f (c i) (x i)| ≤ B^k / k.factorial := by
      rw [abs_mul,abs_div,Nat.abs_cast]
      exact (mul_le_mul (div_le_div_of_nonneg_right (hw k) (Nat.cast_nonneg _))
        hprod (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have he : g.density η f w Δ (draw c x) = (w k / k.factorial * ∏ i, f (c i) (x i)) *
        (price F η.val (g.diagram c x).val * exp (Δ*g.depth x)) := by
      unfold density
      erw [ite_eq_left hx,g.height_eq c hx]
      rfl
    have hp := price_pos F η.val (g.diagram c x).val
    rw [he,abs_mul,abs_of_pos (mul_pos hp (exp_pos _)),g.height_eq c hx,
      mul_assoc,mul_assoc,← exp_add,← add_mul]
    refine (mul_le_mul hw' (g.priced η hs ha c hx) (by positivity) (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring
  have he : g.density η f w Δ (draw c x) = 0 := ite_eq_right hx
  rw [he,abs_zero,zero_mul]
  positivity

theorem integrable_density (hf : ∀ i, Continuous (f i)) (hw : ∀ k, |w k| ≤ 1)
    (hs : Placement.loss F η.val ≤ σ) (ha : 0 ≤ Δ+2*σ) (hu : 2*(Δ+2*σ) < 3) :
    Integrable (fun y => |g.density η f w Δ y| * exp (σ*g.height y)) sample := by
  obtain ⟨B,hB,hf'⟩ := window_bound f q hf
  refine sample_integrable (exp_pos η.val).le (mul_pos hB (g.priceBase_pos η (Δ+2*σ) σ)) ha hu
    ((g.measurable_density η f w hf).abs.mul ((g.measurable_height.const_mul σ).exp)) ?_
  intro k c x
  rw [abs_of_nonneg (by positivity)]
  exact g.density_bound η f w hB hf' hw hs ha c x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Layout
end
