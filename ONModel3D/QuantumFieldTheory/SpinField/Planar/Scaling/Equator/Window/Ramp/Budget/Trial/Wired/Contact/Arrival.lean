module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Erase

/-! On arrival at the double charge the untouched root contributes
one ordinary response. Replace its positive-field leg in the actual
remaining environment, remove the field only on this branch, and
reassemble the two labels in the physical graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact

open MeasureTheory NonGaussian.Bridge Thermal.Length.Arrival Thermal.Length.Weak
open Thermal.Ring.Patch (fixed)
open NonGaussian.Bridge.Chain.Signed (environment)
open Current.Twist.Row.Label (erase_four)
open scoped ENNReal

variable {V E α : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (g : NonGaussian.Bridge.Graph V E) (S H : Finset V) (x v : V) {t K : ℝ}

private theorem restore (ht : 0 ≤ t) (y : V) :
    enter (ghost g S ht) 1 (some v) (stop x H)
        (fun j r => ENNReal.ofReal (four (ghost g S ht) j (some y) (some x) (some x) (erase*r))) ≤
      ENNReal.ofReal (four g x x v y 1) := by
  let G := ghost g S ht
  let F (j : Option V) (r : Option V → ℝ) :=
    ENNReal.ofReal (four G j (some y) (some x) (some x) r)
  have h₁ : enter G erase (some v) (stop x H) F =
      ENNReal.ofReal (four g x x v y 1) := by
    unfold F G
    rw [four_rejoin _ erase_nonneg (stop_root H x) (stop_root H x),
      erase_four _ _ ht (show (erase : Option V → ℝ) none = 0 from rfl)]
    change ENNReal.ofReal (four g v y x x 1) = _
    rw [four, four, Sector.residual_comm, add_comm (Pi.single y 1)]
  refine le_trans ?_ h₁.le
  refine tsum_le_tsum fun p => arrival_delete G erase_nonneg erase_le _ _ ?_
    (F := F p.val.2) (four_continuous ..).measurable.ennreal_ofReal
  rintro (_|i) hi
  · exact (p.property.2.1 _ hi (stop_ghost H x)).elim
  rfl

theorem arrive (ht : 0 ≤ t) (hS : S ⊆ H) (T : Finset α) (f : α → V)
    (hf : ∀ i ∈ T, f i ∈ H) (hK : 0 ≤ K)
    (h : ∀ q : V → ℝ, 0 ≤ q → q ≤ 1 → (∀ i ∈ H, q i = 1) →
      fixed (environment g q) x S ≤ K * ∑ i ∈ T, response (environment g q) 1 x (f i)) :
    ENNReal.ofReal (four (ghost g S ht) (some v) none (some x) (some x) 1) ≤
      ENNReal.ofReal (K * ∑ i ∈ T, four g x x v (f i) 1) + remainder g S H x v ht := by
  let G := ghost g S ht
  let F (i : α) (j : Option V) (r : Option V → ℝ) :=
    ENNReal.ofReal (four G j (some (f i)) (some x) (some x) (erase*r))
  let B (j : Option V) (r : Option V → ℝ) := if j = some x then 0 else
    ENNReal.ofReal (four G j none (some x) (some x) r)
  have hm (i j) : Measurable (F i j) :=
    ((four_continuous ..).measurable.ennreal_ofReal).comp (measurable_const.mul measurable_id)
  have hs (j) : Measurable (fun r => ∑ i ∈ T, F i j r) :=
    Finset.measurable_sum _ fun i _ => hm i j
  have hb (j) : Measurable (B j) := by
    by_cases hj : j = some x
    · simpa only [B, hj, ite_true] using
        (measurable_const : Measurable (fun _ : Option V → ℝ => (0 : ℝ≥0∞)))
    simpa only [B, ite_eq_right hj] using
      (four_continuous G j none (some x) (some x)).measurable.ennreal_ofReal
  rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_sum_of_nonneg (fun _ _ => four_nonneg ..)]
  refine le_trans ?_ (add_le_add (mul_le_mul_right
    (Finset.sum_le_sum fun i (_ : i ∈ T) => restore g S H x v ht (f i)) _) le_rfl)
  change _ ≤ ENNReal.ofReal K * (∑ i ∈ T, enter G 1 (some v) (stop x H) (F i)) +
    enter G 1 (some v) (stop x H) B
  rw [← enter_sum G T hm, ← enter_mul G _ hs, ← enter_add G (fun j => (hs j).const_mul _) hb,
    ← four_rejoin _ zero_le_one (stop_root H x) (stop_root H x)]
  refine enter_mono G zero_le_one ?_
  intro j _ r hr hq hi
  by_cases hj : j = some x
  · subst j
    refine le_trans ?_ (le_add_of_nonneg_right zero_le)
    have hx : r (some x) = 1 := hi _ (stop_root H x)
    have hn : r none = 1 := hi _ (stop_ghost H x)
    have hd (i) (hi' : i ∈ H) : r (some i) = 1 := hi _ (stop_mem H x hi')
    have he (i) (hi' : i ∈ T) :
        F i (some x) r = ENNReal.ofReal (response (environment g (r ∘ some)) 1 x (f i)) := by
      unfold F G
      rw [Exterior.at_center _ (mul_nonneg erase_nonneg hr), response_erase,
        Pi.mul_apply, erase, hx, one_mul, one_mul, response_one, response,
        Function.comp_apply, Function.comp_apply, hx, hd _ (hf i hi'), Real.sqrt_one,
        one_mul, one_mul]
      rfl
    rw [Exterior.at_center _ hr, hx, one_mul, response_at_entrance g S ht hn hx
      (fun i hi' => hd i (hS hi')), Finset.sum_congr rfl he,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => response_nonneg ..), ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal ((magnet_le_fixed _ S x ht).trans
      (h _ (fun i => hr (some i)) (fun i => hq (some i)) hd))
  refine le_trans ?_ (le_add_of_nonneg_left zero_le)
  simp only [B, ite_eq_right hj]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact
