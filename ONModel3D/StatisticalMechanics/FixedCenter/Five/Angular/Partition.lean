module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Definition

/-! The shifted angular partition function and the product formula for an
individual flow. The zero shift recovers the ordinary angular table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Finset MeasureTheory PhaseDiagram
open Large.Plane (charge tableWeight tablePartition tablePartition_zero continuous_shifted)
open Moderate.Exchange (tableGain tableLog tableRatio edgeTable one_le_tableRatio
  continuous_edgeTable)
open Moderate.Coupling (tableSum tableSum_pos)

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {J t : E → ℝ}
  {D : ℝ} {w : V → ℝ}

theorem Z_eq (u v : E → V) (J t : E → ℝ) (w : V → ℝ) :
    Z u v J t w = (tablePartition (charge u v) (edgeTable u v J w) (Sum.elim t 0)).re := by
  rw [Z, tableRatio, tableSum, mul_div_cancel₀ _ (XY.partition_pos _ _ _).ne']

theorem Z_zero (u v : E → V) (J : E → ℝ) (w : V → ℝ) : Z u v J 0 w = tableSum u v J w := by
  have h : (Sum.elim 0 0 : E ⊕ V → ℝ) = 0 := funext fun x => by cases x <;> rfl
  rw [Z_eq, h, tablePartition_zero, Complex.ofReal_re]
  rfl

theorem F_zero (u v : E → V) (J : E → ℝ) (w : V → ℝ) :
    F u v J 0 w = tableLog u v J w := by rw [F, Z_zero]; rfl

theorem continuous_Z (u v : E → V) (J t : E → ℝ) : Continuous (Z u v J t) := by
  let G (x : V → ℝ) (y : V → Circle) :=
    tableWeight (charge u v) (edgeTable u v J x) (Sum.elim t 0) y
  have hG : Continuous (Function.uncurry G) :=
    (continuous_finsetSum _ fun k _ => (Complex.continuous_ofReal.comp
      ((continuous_edgeTable k).comp continuous_fst)).mul
        ((continuous_shifted (charge u v k)).comp
          (continuous_const.prodMk continuous_snd))).cexp
  have hc : Continuous (fun x => ∫ y, G x y ∂XY.product V) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := XY.product V) hG isCompact_univ
  exact (Complex.continuous_re.comp hc).congr fun w => (Z_eq u v J t w).symm

variable [DecidableEq V]

theorem Z_pos (h : Network u v J D) (t : E → ℝ) (w : V → ℝ) : 0 < Z u v J t w :=
  mul_pos (tableSum_pos _) (zero_lt_one.trans_le (one_le_tableRatio h.strength _ _))

theorem F_eq (h : Network u v J D) (t : E → ℝ) (w : V → ℝ) :
    F u v J t w = tableLog u v J w + tableGain u v J t w :=
  Real.log_mul (tableSum_pos w).ne' (zero_lt_one.trans_le (one_le_tableRatio h.strength t w)).ne'

theorem continuous_F (h : Network u v J D) (t : E → ℝ) : Continuous (F u v J t) :=
  (continuous_Z u v J t).log fun w => (Z_pos h t w).ne'

omit [Fintype V] in
theorem atom_nonneg (h : Network u v J D) (t : E → ℝ) (m : Flow E) :
    0 ≤ atom u v J t m :=
  XY.Current.sector_nonneg (character u v) (A := rate J t) (fun a =>
    mul_nonneg (div_nonneg (h.strength a.1) zero_le_two) (Real.exp_pos _).le) _ _

theorem term_nonneg (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (m : Flow E) :
    0 ≤ term u v J t w m :=
  mul_nonneg (atom_nonneg h t m) (prod_nonneg fun i _ => pow_nonneg (hw i) _)

theorem rest_nonneg (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) (m : Flow E) :
    0 ≤ rest u v J t w i m :=
  mul_nonneg (atom_nonneg h t m) (prod_nonneg fun j _ => pow_nonneg (hw j) _)

theorem coeff_nonneg (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) (n : ℕ) :
    0 ≤ coeff u v J t w i n :=
  tsum_nonneg fun _ => rest_nonneg h t hw i _

theorem diff_nonneg (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) (m : Flow E) :
    0 ≤ diff u v J t w i m :=
  mul_nonneg (mul_nonneg (rest_nonneg h t hw i m) (Nat.cast_nonneg _))
    (pow_nonneg (hw i) _)

theorem slope_nonneg (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) :
    0 ≤ slope u v J t w i :=
  div_nonneg (tsum_nonneg fun _ => diff_nonneg h t hw i _) (Z_pos h _ _).le

theorem rest_update (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (r : ℝ) (m : Flow E) :
    rest u v J t (Function.update w i r) i m = rest u v J t w i m := by
  refine congrArg (atom u v J t m * ·) (prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

theorem coeff_update (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (r : ℝ) (n : ℕ) :
    coeff u v J t (Function.update w i r) i n = coeff u v J t w i n :=
  tsum_congr fun _ => rest_update _ _ _ _ _ _ _ _

theorem term_eq (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (m : Flow E) :
    term u v J t w m = rest u v J t w i m * w i ^ count u v m i := by
  rw [term, rest, mul_assoc, prod_erase_mul _ _ (mem_univ i)]

theorem term_update (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (r : ℝ) (m : Flow E) :
    term u v J t (Function.update w i r) m = rest u v J t w i m * r ^ count u v m i := by
  rw [term_eq _ _ _ _ _ i, rest_update, Function.update_self]

theorem diff_update (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (r : ℝ) (m : Flow E) :
    diff u v J t (Function.update w i r) i m =
      rest u v J t w i m * count u v m i * r ^ (count u v m i - 1) := by
  rw [diff, rest_update, Function.update_self]

theorem mul_diff (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (m : Flow E) :
    w i * diff u v J t w i m = term u v J t w m * count u v m i := by
  rw [diff, term_eq _ _ _ _ _ i]
  cases count u v m i with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
