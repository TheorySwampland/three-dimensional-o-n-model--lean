module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Dose
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Layer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Positive signs outside a region raise the heights and lower the weights. The
change of a weight is at most twice the weight times the influence of the outer
layer of the region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Color (amplitude covariance height)
open Local (layer)
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {E : Axes N} {n : ℕ} {Λ : Finset Site} {i z w : Site} {a : Site → ℝ}

theorem height_le_raised (hβ : 0 ≤ β) (ha : ∀ z, 0 ≤ a z) (Λ : Finset Site) (z : Site) :
    height β 0 a z ≤ raised β Λ a z :=
  mul_le_mul_of_nonneg_left (Color.magnet_le_plusBox hβ ha 0 Λ z) (ha z)

theorem raised_sub_le (hβ : 0 ≤ β) (ha : ∀ z, a z ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Λ) :
    raised β Λ a z - height β 0 a z ≤ ∑ w ∈ layer Λ, covariance β 0 a z w := by
  have h0 := fun z => (ha z).1
  have h := Local.abs_plus_sub_state_le (Λ := Λ) (A := {z}) (F := fun ω => sign (ω z)) (B := 1)
    (Frozen.bond_nonneg hβ h0) (Frozen.site_nonneg le_rfl h0) (Finset.singleton_subset_iff.mpr hz)
    (fun ω ω' h => congrArg sign (h z (by simp))) fun ω => (Frozen.sign_abs _).le
  rw [one_mul, Finset.sum_singleton] at h
  have h1 := (le_abs_self _).trans h
  have h2 : 0 ≤ ∑ w ∈ layer Λ, covariance β 0 a z w :=
    Finset.sum_nonneg fun w _ => Color.covariance_nonneg hβ le_rfl h0 z w
  rw [raised, height, ← mul_sub]
  exact (mul_le_mul_of_nonneg_left h1 (h0 z)).trans (mul_le_of_le_one_left h2 (ha z).2)

/-- A site outside a region is far from a window with a margin. -/
theorem le_dist_of_not_mem {r l : ℕ} (h : move i (box (r + l)) ⊆ Λ) (hz : z ∈ move i (box r))
    (hw : w ∉ Λ) : (l:ℝ) ≤ dist z w := by
  have h1 : w ∉ move i (box (r + l)) := fun hm => hw (h hm)
  rw [mem_window] at h1
  push Not at h1
  obtain ⟨j, hj⟩ := h1
  have h2 := mem_window.mp hz j
  have h3 := abs_sub_le (w j) (z j) (i j)
  have h4 : (l:ℤ) ≤ |z j - w j| := by
    rw [abs_sub_comm]
    push_cast at hj
    linarith only [hj, h2, h3]
  have h5 : ((|z j - w j| : ℤ) : ℝ) = dist (z j) (w j) := by
    rw [Int.dist_eq, Int.cast_abs, Int.cast_sub]
  refine le_trans ?_ (dist_le_pi_dist z w j)
  rw [← h5]
  exact_mod_cast h4

/-- A relative increase of the heights which is bounded by portions. -/
theorem surplus_sub_le {x y x' y' p q : Site → ℝ} (hβ : 0 < β) (hn : 1 ≤ n) (hx : ∀ z, 0 < x z)
    (hy : ∀ z, 0 < y z) (hx' : ∀ z, x z ≤ x' z) (hy' : ∀ z, y z ≤ y' z) (hp0 : ∀ z, 0 ≤ p z)
    (hq0 : ∀ z, 0 ≤ q z)
    (hp : ∀ z ∈ move i (box (reach n)), min 1 ((x' z - x z) / x z) ≤ p z)
    (hq : ∀ z ∈ move i (box (reach n)), min 1 ((y' z - y z) / y z) ≤ q z) :
    surplus β n i x' y' ≤ surplus β n i x y ∧ surplus β n i x y - surplus β n i x' y' ≤
      2 * surplus β n i x y * ∑ z ∈ move i (box (reach n)), (p z + q z) := by
  let W := move i (box (reach n))
  let δ := ∑ z ∈ W, ((x' z - x z) / x z + (y' z - y z) / y z)
  have hu (z) : 0 ≤ (x' z - x z) / x z := div_nonneg (sub_nonneg.mpr (hx' z)) (hx z).le
  have hv (z) : 0 ≤ (y' z - y z) / y z := div_nonneg (sub_nonneg.mpr (hy' z)) (hy z).le
  have hle (z) (hz : z ∈ W) : (x' z - x z) / x z + (y' z - y z) / y z ≤ δ :=
    Finset.single_le_sum (f := fun z => (x' z - x z) / x z + (y' z - y z) / y z)
      (fun z _ => add_nonneg (hu z) (hv z)) hz
  have hδ : 0 ≤ δ := Finset.sum_nonneg fun z _ => add_nonneg (hu z) (hv z)
  have h := (surplus_shape (β := β) hn i).compare hβ (r := 1 + δ) (by linarith only [hδ])
    (fun z _ => hx z) (fun z _ => hy z) (x' := x') (y' := y')
    (fun z hz => ⟨hx' z, by
      have h1 := (div_le_iff₀ (hx z)).mp (by linarith only [hle z hz, hv z] :
        (x' z - x z) / x z ≤ δ)
      linarith only [h1]⟩)
    fun z hz => ⟨hy' z, by
      have h1 := (div_le_iff₀ (hy z)).mp (by linarith only [hle z hz, hu z] :
        (y' z - y z) / y z ≤ δ)
      linarith only [h1]⟩
  have h1 : surplus β n i x' y' ≤ surplus β n i x y := h.1
  have h2 : surplus β n i x y ≤ (1 + δ) ^ 2 * surplus β n i x' y' := h.2
  have hs : 0 < surplus β n i x y :=
    (surplus_shape hn i).pos hβ (fun z _ => hx z) fun z _ => hy z
  have hs' : 0 < surplus β n i x' y' := (surplus_shape hn i).pos hβ
    (fun z _ => (hx z).trans_le (hx' z)) fun z _ => (hy z).trans_le (hy' z)
  refine ⟨h1, ?_⟩
  let m := ∑ z ∈ W, (p z + q z)
  have hm (z) (hz : z ∈ W) : p z + q z ≤ m := Finset.single_le_sum
    (f := fun z => p z + q z) (fun z _ => add_nonneg (hp0 z) (hq0 z)) hz
  change _ ≤ 2 * surplus β n i x y * m
  by_cases hc : ∀ z ∈ W, (x' z - x z) / x z ≤ 1 ∧ (y' z - y z) / y z ≤ 1
  · have h3 : δ ≤ m := Finset.sum_le_sum fun z hz => add_le_add
      ((min_eq_right (hc z hz).1).symm.trans_le (hp z hz))
        ((min_eq_right (hc z hz).2).symm.trans_le (hq z hz))
    have h4 : surplus β n i x y * (1 - 2 * δ) ≤ surplus β n i x' y' := by
      rcases le_total (1 - 2 * δ) 0 with h5 | h5
      · exact (mul_nonpos_of_nonneg_of_nonpos hs.le h5).trans hs'.le
      · refine (mul_le_mul_of_nonneg_right h2 h5).trans ?_
        have h6 : (1 + δ) ^ 2 * (1 - 2 * δ) ≤ 1 := by
          have := mul_nonneg (sq_nonneg δ) hδ
          linarith only [this, sq_nonneg δ]
        have h7 := mul_le_mul_of_nonneg_right h6 hs'.le
        linarith only [h7]
    have h5 := mul_le_mul_of_nonneg_left h3 hs.le
    linarith only [h4, h5]
  · push Not at hc
    obtain ⟨z, hz, hz'⟩ := hc
    have h3 : 1 ≤ m := by
      refine le_trans ?_ (hm z hz)
      by_cases h4 : (x' z - x z) / x z ≤ 1
      · have := hq z hz
        rw [min_eq_left (hz' h4).le] at this
        linarith only [this, hp0 z]
      · have := hp z hz
        rw [min_eq_left (not_le.mp h4).le] at this
        linarith only [this, hq0 z]
    have h4 := mul_le_mul_of_nonneg_left h3 hs.le
    linarith only [h4, hs, hs']

/-- The change of the weight in an environment. -/
theorem cost_sub_le (hβ : 0 < β) (hn : 1 ≤ n) {η : SpinConfiguration N}
    (hη : ∀ z, 0 < height β 0 (amplitude E.p η) z ∧ 0 < height β 0 (amplitude E.q η) z)
    (h : move i (box (reach n)) ⊆ Λ) :
    raisedCost β E n Λ i η ∈ Set.Icc 1 (cost β E n i η) ∧
      cost β E n i η - raisedCost β E n Λ i η ≤
        2 * (cost β E n i η * dose β E n (layer Λ) i η) := by
  have ha := fun z => (amplitude_mem_p E η z).1
  have hb := fun z => (amplitude_mem_q E η z).1
  have hx := height_le_raised hβ.le ha Λ
  have hy := height_le_raised hβ.le hb Λ
  have h1 := surplus_sub_le (i := i) (p := fun z => portion β E.p (layer Λ) z η)
    (q := fun z => portion β E.q (layer Λ) z η) hβ hn (fun z => (hη z).1) (fun z => (hη z).2) hx hy
    (fun z => (portion_mem hβ.le _ _ z η).1) (fun z => (portion_mem hβ.le _ _ z η).1)
    (fun z hz => min_le_min le_rfl (div_le_div_of_nonneg_right
      (raised_sub_le hβ.le (amplitude_mem_p E η) (h hz)) (hη z).1.le))
    fun z hz => min_le_min le_rfl (div_le_div_of_nonneg_right
      (raised_sub_le hβ.le (amplitude_mem_q E η) (h hz)) (hη z).2.le)
  have hd := (dose_mem hβ.le E n (layer Λ) i η).1
  have h2 : 1 ≤ raisedCost β E n Λ i η := one_le_weight hβ.le
    (fun z => (hη z).1.le.trans (hx z)) (fun z => (hη z).2.le.trans (hy z)) n i
  have e1 : cost β E n i η = 1 + surplus β n i _ _ := weight_eq _ _ _ _ _
  have e2 : raisedCost β E n Λ i η = 1 + surplus β n i _ _ := weight_eq _ _ _ _ _
  refine ⟨⟨h2, ?_⟩, ?_⟩
  · rw [e1, e2]
    exact add_le_add le_rfl h1.1
  · rw [e1, e2, add_sub_add_left_eq_sub]
    refine h1.2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hd) zero_le_two
    linarith only

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
