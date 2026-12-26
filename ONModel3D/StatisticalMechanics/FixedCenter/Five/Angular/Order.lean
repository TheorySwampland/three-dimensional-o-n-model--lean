module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Derivative
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Differentiating the order comparisons of the ordinary and shifted
tables. The statements include zero squared radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Moderate.Exchange (tableGain tableRatio tableLog tableGain_mono tableLog_update
  tableLog_supermodular one_le_tableRatio)
open Moderate.Coupling (tableSum)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {w : V → ℝ}

theorem deriv_Z (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun z => Z u v J t (Function.update w i z))
      (Z u v J t (Function.update w i s) * slope u v J t (Function.update w i s) i)
      (Set.Ici 0) s := by
  simpa only [F, Real.exp_log (Z_pos h _ _)] using (deriv_update h t hw i hs).exp

theorem deriv_tableSum (h : Network u v J D) (hw : 0 ≤ w) (i : V) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun z => tableSum u v J (Function.update w i z))
      (tableSum u v J (Function.update w i s) * slope u v J 0 (Function.update w i s) i)
      (Set.Ici 0) s := by
  simpa only [Z_zero] using deriv_Z h 0 hw i hs

theorem deriv_tableLog (h : Network u v J D) (hw : 0 ≤ w) (i : V) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun z => tableLog u v J (Function.update w i z))
      (slope u v J 0 (Function.update w i s) i) (Set.Ici 0) s := by
  simpa only [F_zero] using deriv_update h 0 hw i hs

theorem deriv_tableGain (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun z => tableGain u v J t (Function.update w i z))
      (slope u v J t (Function.update w i s) i - slope u v J 0 (Function.update w i s) i)
      (Set.Ici 0) s := by
  have hd := (deriv_update h t hw i hs).fun_sub (deriv_tableLog h hw i hs)
  simpa only [F_eq h, add_sub_cancel_left] using hd

theorem deriv_tableRatio (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun z => tableRatio u v J t (Function.update w i z))
      (tableRatio u v J t (Function.update w i s) *
        (slope u v J t (Function.update w i s) i - slope u v J 0 (Function.update w i s) i))
      (Set.Ici 0) s := by
  have hp (x) : 0 < tableRatio u v J t x := zero_lt_one.trans_le (one_le_tableRatio h.strength t x)
  simpa only [tableGain, Real.exp_log (hp _)] using (deriv_tableGain h t hw i hs).exp

theorem slope_shift (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) :
    slope u v J 0 w i ≤ slope u v J t w i := by
  have hm : MonotoneOn (fun z => tableGain u v J t (Function.update w i z)) (Set.Ici 0) :=
    fun _ _ _ _ hst => tableGain_mono h.strength t (Function.update_mono hst)
  have hd := deriv_tableGain h t hw i (show 0 ≤ w i from hw i)
  rw [Function.update_eq_self] at hd
  rw [← sub_nonneg, ← hd.derivWithin (uniqueDiffOn_Ici 0 _ (hw i))]
  exact hm.derivWithin_nonneg

theorem slope_le (h : Network u v J D) (hw : w ∈ Set.Icc 0 1) (i : V) :
    slope u v J 0 w i ≤ D ^ 2 / 2 := by
  have hm : MonotoneOn (fun z => D ^ 2 / 2 * z - tableLog u v J (Function.update w i z))
      (Set.Ici 0) := by
    intro s hs t _ hst
    have ht := (tableLog_update h.off h.strength zero_le_one h.degree
      (x := w) (fun j => hw.2 j) i (Set.mem_Ici.mp hs) hst).2
    linarith only [ht]
  have hd := ((hasDerivAt_id' (w i)).hasDerivWithinAt.const_mul (D ^ 2 / 2)).fun_sub
    (deriv_tableLog h hw.1 i (show 0 ≤ w i from hw.1 i))
  rw [Function.update_eq_self, mul_one] at hd
  rw [← sub_nonneg, ← hd.derivWithin (uniqueDiffOn_Ici 0 _ (hw.1 i))]
  exact hm.derivWithin_nonneg

theorem slope_mono (h : Network u v J D) {x y : V → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    {i : V} (hi : x i = y i) : slope u v J 0 x i ≤ slope u v J 0 y i := by
  have hm : MonotoneOn (fun z => tableLog u v J (Function.update y i z) -
      tableLog u v J (Function.update x i z)) (Set.Ici 0) := by
    intro s _ t _ hst
    have hsup : Function.update y i s ⊔ Function.update x i t = Function.update y i t := by
      funext j
      by_cases hj : j = i
      · simp [hj, sup_eq_right.mpr hst]
      · simp [hj, sup_eq_left.mpr (hxy j)]
    have hinf : Function.update y i s ⊓ Function.update x i t = Function.update x i s := by
      funext j
      by_cases hj : j = i
      · simp [hj, inf_eq_left.mpr hst]
      · simp [hj, inf_eq_right.mpr (hxy j)]
    have he := tableLog_supermodular (u := u) (v := v) h.strength
      (Function.update y i s) (Function.update x i t)
    rw [hsup, hinf] at he
    linarith only [he]
  have hs : 0 ≤ x i := hx i
  have hd := (deriv_tableLog h (hx.trans hxy) i hs).fun_sub (deriv_tableLog h hx i hs)
  rw [Function.update_eq_self, hi, Function.update_eq_self] at hd
  rw [← sub_nonneg, ← hd.derivWithin (uniqueDiffOn_Ici 0 _ (hx.trans hxy i))]
  exact hm.derivWithin_nonneg

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
