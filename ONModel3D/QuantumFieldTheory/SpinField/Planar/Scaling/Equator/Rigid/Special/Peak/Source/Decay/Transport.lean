module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Carried
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bounded change of logarithmic length gives a spherical tail even with an arbitrary value at one missing point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter Real Set MeasureTheory
open QFTInfra.Foundation (Point Config radius)
open Motion
open scoped Topology

variable {g : Point 2 → Point 2} {k : Point 2 → ℝ}

def Optical (g : Point 2 → Point 2) (k : Point 2 → ℝ) : Prop :=
  ∀ d ≥ (2:ℝ), ∀ L M : Point 2 → ℝ, Round L →
    (∀ x, 0 < k x → M (g x) = L x + log (k x)) →
      ∃ B > (0:ℝ), Hollow 1 B (Fin.elim0 : Config 2 0) (fun y => exp (-d*M y))

private theorem weight_bound {M : Point 2 → ℝ} {d C : ℝ} (hd : 2 ≤ d)
    (hm : Measurable M) (hC : ∀ y, Motion.base y - M y ≤ C) :
    ∃ B > (0:ℝ), Hollow 1 B (Fin.elim0 : Config 2 0) (fun y => exp (-d*M y)) := by
  refine ⟨exp (d*C),exp_pos _,⟨⟨zero_lt_one,le_rfl⟩,exp_pos _,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,(hm.const_mul _).exp,fun y => ?_⟩⟩
  have he : density y = exp (-2 * Motion.base y) := by
    change (1+quadratic y)^(-(2:ℝ)) = _
    rw [Real.rpow_def_of_pos (add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg y)),
      Motion.base,mul_comm]
  have hb : 0 ≤ Motion.base y := Real.log_nonneg (le_add_of_nonneg_right (quadratic_nonneg _))
  rw [abs_exp,he,← exp_add]
  have hp : 0 ≤ d := by linarith only [hd]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (hC y) hp,mul_le_mul_of_nonneg_right hd hb])

theorem optical_of_inverse (p : Point 2) (f : Point 2 → Point 2) (hf : Measurable f)
    (hk : Measurable k) (hi : ∀ y, y ≠ p → 0 < k (f y) ∧ g (f y) = y)
    (hb : ∃ A : ℝ, ∀ x, 0 < k x → Motion.base (g x) ≤ Motion.base x + log (k x) + A) :
    Optical g k := by
  intro d hd L M hL hM
  obtain ⟨A,hA⟩ := hb
  obtain ⟨C,hC⟩ := hL.2
  have hq : Continuous quadratic := by
    unfold quadratic
    exact (Stress.Geometry.continuous_radius.pow 2).div_const _
  have hl : Measurable L := by
    have hh : Measurable Motion.base := (continuous_const.add hq).measurable.log
    simpa only [sub_add_cancel] using hL.1.continuous.measurable.add hh
  have hm : Measurable M := by
    have he : M = ({p} : Set (Point 2)).piecewise (fun _ => M p) (fun y => L (f y) + log (k (f y))) := by
      funext y
      by_cases hy : y = p
      · simp [hy]
      rw [Set.piecewise_eq_of_notMem _ _ _ (show y ∉ ({p} : Set (Point 2)) from hy)]
      exact ((congrArg M (hi y hy).2).symm.trans (hM _ (hi y hy).1))
    rw [he]
    exact measurable_const.piecewise (measurableSet_singleton _) ((hl.comp hf).add (hk.comp hf).log)
  refine weight_bound (C := max (Motion.base p - M p) (A+C)) hd hm ?_
  intro y
  by_cases hy : y = p
  · rw [hy]
    exact le_max_left ..
  obtain ⟨hk',hg⟩ := hi y hy
  have hu := hA _ hk'
  rw [hg] at hu
  have hv := hM _ hk'
  rw [hg] at hv
  have ht : -C ≤ L (f y) - Motion.base (f y) := (abs_le.mp (hC (f y))).1
  exact le_trans (by linarith only [hu,hv,ht]) (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
