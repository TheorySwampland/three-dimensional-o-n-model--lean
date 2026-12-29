module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.EnergyLimit

/-! Use the triangular denominator equation to commute a local deletion with moment limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Reference.Action Reference.Action.Series MvPowerSeries

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk}
    {w : Density ι e} {v : ℕ → Density ι e}

omit [DecidableEq ι] in
/-- The missing-letter identity holds before projective normalization. -/
theorem Density.raw (w : Density ι e) (i : Site) :
    C (eliminate e i) * w.operator * normalized (eliminate e i) w.operator =
      C (eliminate e i) * w.operator := by
  have he := balance w.operator_zero (eliminate e i)
  let X := normalized (eliminate e i) w.operator
  have hh : (1 - C (eliminate e i)) * X = 0 := by
    exact (_root_.sub_mul 1 (C (eliminate e i)) X).trans
      ((congrArg₂ (· - ·) (one_mul X) (normalized_range w.operator_zero
        (eliminate_square e i))).trans (sub_self X))
  rw [denominator,add_mul,hh,zero_add] at he
  exact he

theorem Density.recursion (w : Density ι e) (i : Site) (d : ι →₀ ℕ) (f : regular hk) :
    w.gamma i d f = eliminate e i (times (w.entry d) f) -
      ∑ a ∈ (antidiagonal d).erase (0,d),
        eliminate e i (times (w.entry a.1) (w.gamma i a.2 f)) := by
  have he := congrArg (coeff d) (w.raw i)
  rw [coeff_mul,coeff_C_mul] at he
  replace he := DFunLike.congr_fun he f
  rw [LinearMap.sum_apply,← add_sum_erase _ _ (show (0,d) ∈ antidiagonal d by simp)] at he
  simp only [coeff_C_mul,mul_apply_eq_comp,coeff_zero_eq_constantCoeff_apply,w.operator_zero,
    one_apply_eq_self] at he
  have hh := normalized_range w.operator_zero (eliminate_square e i)
  replace hh := congrArg (coeff d) hh
  rw [coeff_C_mul] at hh
  have ht := DFunLike.congr_fun hh f
  rw [mul_apply_eq_comp] at ht
  rw [ht] at he
  exact eq_sub_iff_add_eq.mpr he

theorem Density.gamma_limit (h : ∀ d, Strong hk (fun n => (v n).entry d) (w.entry d))
    (i : Site) (f : regular hk) (d : ι →₀ ℕ) :
    Strong hk (fun n => (v n).gamma i d f) (w.gamma i d f) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    simp only [Density.recursion _ i d,sub_eq_add_neg]
    refine ((h d).product (Strong.fixed f)).projected e i |>.plus ?_
    suffices hu : Strong hk (fun n => ∑ a ∈ (antidiagonal d).erase (0,d),
        eliminate e i (times ((v n).entry a.1) ((v n).gamma i a.2 f)))
          (∑ a ∈ (antidiagonal d).erase (0,d),
            eliminate e i (times (w.entry a.1) (w.gamma i a.2 f))) by
      have hv := hu.scaled (-1)
      have hn (u : regular hk) : (-1:ℝ) • u = -u := neg_one_smul ℝ u
      have hn' (u : ℕ → regular hk) : (-1:ℝ) • u = fun n => - u n := funext fun n => hn _
      rw [hn',hn] at hv
      exact hv
    refine Strong.finite _ fun a ha => ?_
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    have ht : a.2 < d := lt_of_le_of_ne (le_add_self.trans_eq (mem_antidiagonal.mp ha)) (fun h' =>
      hne (Prod.ext (by simpa [h'] using mem_antidiagonal.mp ha) h'))
    exact ((h a.1).product (ih a.2 ht)).projected e i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
