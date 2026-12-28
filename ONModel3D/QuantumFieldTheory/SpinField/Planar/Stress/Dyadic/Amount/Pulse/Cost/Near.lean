module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Face

/-! Counting the jointly exceptional pairs near an observed rectangle or near the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open Finset
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Scaling.Equator.Window.Bridge.Overlap (proximity proximity_one faceCost)

variable {B : ℕ} {R : Finset (Site × Site)} {c : Site} {N δ : ℝ}

/-- The row is outside the pinned set and is close to a pin, or else
the column is close to that row. -/
def Near (S : Finset Site) (d : ℝ) (x y : Site) : Prop :=
  (∃ z ∈ S, ‖x - z‖ ≤ 4 * d) ∨ ‖x - y‖ ≤ 2 * d

def guardWeight (B : ℕ) (S : Finset Site) (x y : Site) :=
  root B S x ^ 13 * proximity B y x ^ (3/2 : ℝ)

private theorem ratio_high (hn : 1 ≤ N) (hb : N ^ 14 ≤ (B:ℝ)) {z : ℝ}
    (hz : z ≤ (B:ℝ) / N ^ 14) : N ^ 14 ≤ (B:ℝ) / max 1 z := by
  have h : 0 < N := zero_lt_one.trans_le hn
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < N ^ 14)).mp
    (max_le ((one_le_div (by positivity : 0 < N ^ 14)).mpr hb) hz)

theorem weight_high (hn : 1 ≤ N) (hb : N ^ 14 ≤ (B:ℝ)) {S : Finset Site} {x y : Site}
    (hx : x ∉ S) (hxy : Near S (1 / (4*N^14) * B) x y) :
    N ≤ guardWeight B S x y := by
  have hp := zero_lt_one.trans_le hn
  have hB : 1 ≤ B := by exact_mod_cast (one_le_pow₀ hn).trans hb
  have hs := root_one hB S x
  have ht := proximity_one B y x
  have ht' := Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1:ℝ) ≤ 3/2)
  rw [Real.rpow_one] at ht'
  have he : 4 * (1 / (4*N^14) * (B:ℝ)) = B / N^14 := by ring
  unfold guardWeight
  rcases hxy with ⟨z,hz,hd⟩ | hd
  · have hd' : (radius B S x : ℝ) ≤ B / N ^ 14 := by
      rw [he, ← dist_eq_norm] at hd
      exact (Nat.cast_le.mpr (radius_dist B x hz)).trans ((displacement x z).le.trans hd)
    have hpow : N ^ 14 ≤ root B S x ^ 14 := by
      rw [root_power hB, ratio, ite_eq_right hx]
      exact ratio_high hn hb hd'
    have h : N ≤ root B S x := le_of_pow_le_pow_left₀ (by decide : (14:ℕ) ≠ 0) (zero_le_one.trans hs) hpow
    exact (h.trans (le_self_pow₀ hs (by decide : 13 ≠ 0))).trans
      (le_mul_of_one_le_right (by positivity) (ht.trans ht'))
  have hd' : dist y x ≤ B / N ^ 14 := by
    rw [dist_comm, dist_eq_norm]
    refine hd.trans (le_trans ?_ he.le)
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact ((le_self_pow₀ hn (by decide : 14 ≠ 0)).trans
    ((ratio_high hn hb hd').trans ((le_max_right ..).trans ht'))).trans
      (le_mul_of_one_le_left (zero_le_one.trans (ht.trans ht')) (one_le_pow₀ hs))

def edgeBudget := ∑ n ∈ range 344, faceCost n

theorem sum_guard (hB : 1 ≤ B) (hR : R.card ≤ 343) {V : Finset Site}
    (hv : V ⊆ move c (box (7*B))) :
    (∑ p ∈ V ×ˢ V, guardWeight B (R.biUnion rect) p.1 p.2) ≤
      8000 * edgeBudget * (B:ℝ)^6 := by
  have hr : faceCost R.card ≤ edgeBudget :=
    single_le_sum (f := faceCost) (fun n _ => (Overlap.faceCost_pos n).le)
      (mem_range.mpr (by omega : R.card < 344))
  rw [sum_product, sum_comm]
  refine (sum_le_sum fun y _ => Overlap.face_row hB hv R y).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul (Overlap.total_bound hB hv)
    (mul_le_mul_of_nonneg_right hr (by positivity))
    (mul_nonneg (Overlap.faceCost_pos _).le (by positivity)) (by positivity)).trans_eq ?_
  ring

theorem near_pairs (hδ : 0 < δ) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ B : ℕ in atTop, ∀ (c : Site) (R : Finset (Site × Site)),
      R.card ≤ 343 → ∃ H : Finset (Site × Site), (H.card : ℝ) ≤ δ * (B:ℝ)^6 ∧
        ∀ x ∈ move c (box (7*B)), ∀ y ∈ move c (box (7*B)), x ∉ R.biUnion rect →
          Near (R.biUnion rect) (u*B) x y → (x,y) ∈ H := by
  let N := max 1 (8000 * edgeBudget / δ)
  have hn : 1 ≤ N := le_max_left ..
  have hp := zero_lt_one.trans_le hn
  refine ⟨1 / (4*N^14), by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (N^14))]
    with B hB
  have hb : 1 ≤ B := by exact_mod_cast (one_le_pow₀ hn).trans hB
  intro c R hr
  let V := move c (box (7*B))
  let w (p : Site × Site) := guardWeight B (R.biUnion rect) p.1 p.2
  let H := (V ×ˢ V).filter (fun p => N ≤ w p)
  refine ⟨H, ?_, fun x hx y hy hx' h => mem_filter.mpr
    ⟨mem_product.mpr ⟨hx,hy⟩, weight_high hn hB hx' h⟩⟩
  have hle : 8000 * edgeBudget ≤ N * δ := (div_le_iff₀ hδ).mp (le_max_right ..)
  have hsum : ∑ p ∈ H, w p ≤ 8000 * edgeBudget * (B:ℝ)^6 := by
    refine le_trans ?_ (sum_guard hb hr (Subset.refl V))
    refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun p _ _ => ?_
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (root_one hb _ _)) _)
      (Real.rpow_nonneg (zero_le_one.trans (proximity_one ..)) _)
  have hul : (∑ _p ∈ H, N) ≤ ∑ p ∈ H, w p :=
    sum_le_sum fun _ h => (mem_filter.mp h).2
  rw [sum_const, nsmul_eq_mul] at hul
  refine le_of_mul_le_mul_right (hul.trans (hsum.trans ?_)) hp
  exact (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (B:ℝ)^6)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
