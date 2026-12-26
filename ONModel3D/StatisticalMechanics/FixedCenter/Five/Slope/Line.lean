module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Interval
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Weight

/-! Conditional densities of the share on a single coordinate line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Set
open Split (Box Weight)

local notation "U" => Set.Icc (0 : ℝ) 1

variable {V : Type} [DecidableEq V] {d w : V → ℝ} {f : (V → ℝ) → ℝ}

theorem line_same (d w : V → ℝ) (i : V) (r : ℝ) : line d w i r i = d i * r :=
  Function.update_self _ _ _

theorem line_other {i j : V} (hj : j ≠ i) (d w : V → ℝ) (r : ℝ) :
    line d w i r j = w j := Function.update_of_ne hj _ _

theorem line_mem (hd : Box d) (hw : w ∈ Icc 0 d) (i : V) {r : ℝ} (hr : r ∈ U) :
    line d w i r ∈ Icc 0 d := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j
      rw [line_same]
      exact mul_nonneg (hd.pos i).le hr.1
    rw [line_other h]
    exact hw.1 j
  · intro j
    by_cases h : j = i
    · subst j
      rw [line_same]
      exact mul_le_of_le_one_right (hd.pos i).le hr.2
    rw [line_other h]
    exact hw.2 j

theorem line_cont (d w : V → ℝ) (i : V) : Continuous (line d w i) := by
  unfold line
  fun_prop

theorem line_flip (d w : V → ℝ) (i : V) (r : ℝ) :
    d - line d w i r = line d (d-w) i (1-r) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [Pi.sub_apply, line_same, line_same]
    ring
  rw [Pi.sub_apply, line_other hj, line_other hj, Pi.sub_apply]

theorem normal_pos (hd : Box d) (hf : Weight d f) (hw : w ∈ Icc 0 d) (i : V) :
    0 < normal d f w i := by
  have hc : Continuous (fun r => f (line d w i r)) := hf.cont.comp (line_cont _ _ _)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hc.continuousOn
  refine (hf.pos _ (line_mem hd hw i hx)).trans_le ?_
  rw [← integral_unit_const (f (line d w i x))]
  exact integral_unit_mono continuousOn_const hc.continuousOn fun y hy => hmin hy

theorem density_pos (hd : Box d) (hf : Weight d f) (hw : w ∈ Icc 0 d) (i : V)
    {r : ℝ} (hr : r ∈ U) : 0 < density d f w i r :=
  div_pos (hf.pos _ (line_mem hd hw i hr)) (normal_pos hd hf hw i)

theorem density_cont (d : V → ℝ) (hf : Weight d f) (w : V → ℝ) (i : V) :
    Continuous (density d f w i) :=
  (hf.cont.comp (line_cont d w i)).div_const _

theorem density_integral (hd : Box d) (hf : Weight d f) (hw : w ∈ Icc 0 d) (i : V) :
    (∫ r in U, density d f w i r) = 1 := by
  simp only [density, integral_div]
  exact div_self (normal_pos hd hf hw i).ne'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
