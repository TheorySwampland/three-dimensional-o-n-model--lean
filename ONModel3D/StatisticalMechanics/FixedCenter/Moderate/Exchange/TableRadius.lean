module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The logarithms of the partition function of the angles and of its conditional
ratio as functions of the squared radii. The first is supermodular, the second is
nonnegative and nondecreasing, research/critical-state/work/moderate.md,
section 7.1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}

/-- The couplings of the angles for a table of squared radii. -/
def edgeTable (u v : E → I) (J : E → ℝ) (x : I → ℝ) : E ⊕ I → ℝ :=
  Sum.elim (fun e => J e * (√(x (u e)) * √(x (v e)))) 0

/-- The logarithm `F` of the ordinary partition function of the angles. -/
def tableLog (u v : E → I) (J : E → ℝ) (x : I → ℝ) : ℝ :=
  Real.log (XY.partition (charge u v) (edgeTable u v J x) 1)

/-- The ratio of the twisted and the ordinary partition function of the angles. -/
def tableRatio (u v : E → I) (J t : E → ℝ) (x : I → ℝ) : ℝ :=
  (tablePartition (charge u v) (edgeTable u v J x) (Sum.elim t 0)).re /
    XY.partition (charge u v) (edgeTable u v J x) 1

/-- The logarithmic increase `a` of the partition function by a table of rotations. -/
def tableGain (u v : E → I) (J t : E → ℝ) (x : I → ℝ) : ℝ := Real.log (tableRatio u v J t x)

variable {u v : E → I} {J : E → ℝ}

omit [Fintype I] [Fintype E] in
theorem edgeTable_nonneg (hJ : ∀ e, 0 ≤ J e) (x : I → ℝ) (k : E ⊕ I) :
    0 ≤ edgeTable u v J x k := by
  cases k with
  | inl e => exact mul_nonneg (hJ e) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  | inr i => exact le_rfl

omit [Fintype I] [Fintype E] in
theorem coupling_eq (hab : a ≠ b) (σ : I → Spin N) :
    coupling a b u v J 0 σ = edgeTable u v J fun i => planar a b (σ i) := by
  have hr (i : I) : √(planar a b (σ i)) = radius a b (σ i) := by
    rw [planar, ← radius_sq hab, Real.sqrt_sq (radius_nonneg _)]
  funext k
  cases k <;> simp [coupling, edgeTable, hr]

theorem localRatio_eq (hab : a ≠ b) (t : E → ℝ) (σ : I → Spin N) :
    localRatio a b u v J 0 t σ = tableRatio u v J t fun i => planar a b (σ i) := by
  rw [localRatio, coupling_eq hab, tableRatio]

theorem one_le_tableRatio (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (x : I → ℝ) :
    1 ≤ tableRatio u v J t x :=
  (one_le_div (XY.partition_pos _ _ _)).mpr (partition_le_table _ (edgeTable_nonneg hJ x) _)

theorem tableGain_nonneg (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (x : I → ℝ) :
    0 ≤ tableGain u v J t x := Real.log_nonneg (one_le_tableRatio hJ t x)

/-- The product of the twisted partition function of one table and the ordinary partition
function of another one is largest when the first table dominates the second. -/
theorem partition_sup_inf (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (x y : I → ℝ) :
    (tablePartition (charge u v) (edgeTable u v J x) (Sum.elim t 0)).re *
        XY.partition (charge u v) (edgeTable u v J y) 1 ≤
      (tablePartition (charge u v) (edgeTable u v J (x ⊔ y)) (Sum.elim t 0)).re *
        XY.partition (charge u v) (edgeTable u v J (x ⊓ y)) 1 := by
  have hs (i : I) : √((x ⊔ y) i) = max √(x i) √(y i) := Monotone.map_max fun _ _ h => Real.sqrt_le_sqrt h
  have hi (i : I) : √((x ⊓ y) i) = min √(x i) √(y i) := Monotone.map_min fun _ _ h => Real.sqrt_le_sqrt h
  have key (p q r s : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
      p*q + r*s ≤ max p r * max q s + min p r * min q s ∧
        |p*q - r*s| ≤ max p r * max q s - min p r * min q s := by
    rcases le_total p r with h | h <;> rcases le_total q s with k | k <;>
      simp only [h, k, max_eq_left, max_eq_right, min_eq_left, min_eq_right, abs_le] <;>
      refine ⟨?_,?_,?_⟩ <;>
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k), mul_nonneg hp hq,
        mul_nonneg hr hs, mul_nonneg hp (sub_nonneg.mpr k), mul_nonneg hq (sub_nonneg.mpr h),
        mul_nonneg hr (sub_nonneg.mpr k), mul_nonneg hs (sub_nonneg.mpr h)]
  have h := partition_cross_le (charge u v) (A := edgeTable u v J x) (B := edgeTable u v J y)
    (A' := edgeTable u v J (x ⊔ y)) (B' := edgeTable u v J (x ⊓ y)) (Sum.elim t 0)
    (fun k => by
      cases k with
      | inl e =>
        have h := (key √(x (u e)) √(x (v e)) √(y (u e)) √(y (v e)) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).1
        have hx := edgeTable_nonneg (u := u) (v := v) hJ x (.inl e)
        have hy := edgeTable_nonneg (u := u) (v := v) hJ y (.inl e)
        rw [abs_of_nonneg (add_nonneg hx hy)]
        simp only [edgeTable, Sum.elim_inl, hs, hi, ← mul_add]
        exact mul_le_mul_of_nonneg_left h (hJ e)
      | inr i => simp [edgeTable])
    (fun k => by
      cases k with
      | inl e =>
        have h := (key √(x (u e)) √(x (v e)) √(y (u e)) √(y (v e)) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).2
        simp only [edgeTable, Sum.elim_inl, hs, hi, ← mul_sub, abs_mul, abs_of_nonneg (hJ e)]
        exact mul_le_mul_of_nonneg_left h (hJ e)
      | inr i => simp [edgeTable])
  simpa only [tablePartition_zero, Complex.re_mul_ofReal] using h

/-- The logarithmic partition function of the angles is supermodular in the squared radii. -/
theorem tableLog_supermodular (hJ : ∀ e, 0 ≤ J e) (x y : I → ℝ) :
    tableLog u v J x + tableLog u v J y ≤ tableLog u v J (x ⊔ y) + tableLog u v J (x ⊓ y) := by
  have h := partition_sup_inf (u := u) (v := v) hJ 0 x y
  have h0 : (Sum.elim 0 0 : E ⊕ I → ℝ) = 0 := by
    funext k
    cases k <;> rfl
  rw [h0, tablePartition_zero, tablePartition_zero, Complex.ofReal_re, Complex.ofReal_re] at h
  have hp (z : I → ℝ) := XY.partition_pos (charge u v) (edgeTable u v J z) 1
  rw [tableLog, tableLog, tableLog, tableLog, ← Real.log_mul (hp _).ne' (hp _).ne',
    ← Real.log_mul (hp _).ne' (hp _).ne']
  exact Real.log_le_log (mul_pos (hp _) (hp _)) h

/-- The conditional ratio is nondecreasing in the squared radii. -/
theorem tableRatio_mono (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) {x y : I → ℝ} (hxy : x ≤ y) :
    tableRatio u v J t x ≤ tableRatio u v J t y := by
  have h := partition_sup_inf (u := u) (v := v) hJ t x y
  rw [sup_eq_right.mpr hxy, inf_eq_left.mpr hxy] at h
  exact (div_le_div_iff₀ (XY.partition_pos _ _ _) (XY.partition_pos _ _ _)).mpr h

theorem tableGain_mono (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) {x y : I → ℝ} (hxy : x ≤ y) :
    tableGain u v J t x ≤ tableGain u v J t y :=
  Real.log_le_log (zero_lt_one.trans_le (one_le_tableRatio hJ t x)) (tableRatio_mono hJ t hxy)

/-- The conditional ratio of a plane is nondecreasing in its squared radii. -/
theorem localRatio_mono (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) {σ τ : I → Spin N}
    (h : ∀ i, planar a b (σ i) ≤ planar a b (τ i)) :
    localRatio a b u v J 0 t σ ≤ localRatio a b u v J 0 t τ := by
  rw [localRatio_eq hab, localRatio_eq hab]
  exact tableRatio_mono hJ t h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
