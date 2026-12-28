module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse.System

/-! The DLR identity on a moving formal orbit. At the first degree
where a defect could occur, changing coordinates leaves that degree
fixed. Repeated prediction transports the defect to the root, where
ordinary posterior decay forces its coefficient to vanish. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse.System

open Filter MvPowerSeries
open scoped Topology

variable {ι : Type} [Fintype ι] {E W : Type*} [AddCommGroup W] [Module (MvPowerSeries ι ℝ) W]
    {F : ι → MvPowerSeries ι ℝ} (R : System F E W)
    (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)

include hz hd

private theorem move (d : ι →₀ ℕ)
    (h : ∀ u : ι →₀ ℕ, u.degree < d.degree →
      ∀ i v, R.condition i v = 0 → coeff u (R.value v) = 0)
    (i : Site) (w : W) (hw : R.condition i w = 0) (n : ℕ) :
    coeff d (R.value w) = coeff d (R.value (R.backward^[n] w)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := R.deleted (R.ancestor hw n)
    rw [Function.iterate_succ_apply',ih,R.reverse (R.backward^[n] w)]
    exact leading hz hd _ d (fun u hu => h u hu _ _ he)

theorem vanish (hm : R.Decays) (i : Site) (w : W) (hw : R.condition i w = 0) :
    R.value w = 0 := by
  have aux (k : ℕ) : ∀ d : ι →₀ ℕ, d.degree = k →
      ∀ j v, R.condition j v = 0 → coeff d (R.value v) = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rintro d rfl j v hv
      have he (a : ι →₀ ℕ) (ha : a.degree < d.degree) :
          ∀ j y, R.condition j y = 0 → coeff a (R.value y) = 0 :=
        ih a.degree ha a rfl
      have hl (a : ι →₀ ℕ) (ha : a.degree < d.degree) (y) : coeff a (R.defect 0 y) = 0 := by
        rw [defect_apply,← map_sub]
        exact he a ha 0 _ (R.centered _ _)
      have ht : Tendsto (fun _ : ℕ => coeff d (R.value v)) atTop (𝓝 0) := by
        refine (hm d (R.initial v)).congr' ?_
        filter_upwards [R.root j] with n hn
        have hk := R.ancestor hv n
        rw [hn] at hk
        rw [← R.restrict_iterate,← R.reduce _ _ d hl,R.defect_apply,hk,map_zero,sub_zero]
        exact (R.move hz hd d he j v hv n).symm
      exact tendsto_nhds_unique tendsto_const_nhds ht
  ext d
  rw [map_zero]
  exact aux d.degree d rfl i w hw

theorem dlr (hm : R.Decays) (i : Site) (w : W) :
    R.value (R.condition i w) = R.value w := by
  have he := R.vanish hz hd hm i _ (R.centered i w)
  rw [map_sub,sub_eq_zero] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse.System
