module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! A concave approximation to the constant one vanishing at the two endpoints.
Its derivative compares the two boundary terms in `centerstep/heat.md` (4) using
just the order of the coupled coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open Filter Set
open scoped Topology

def interiorWeight (b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 - Real.exp (-(n*x))) * (1 - Real.exp (-(n*(b-x))))

def boundaryFlux (b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  n * (Real.exp (-(n*x)) - Real.exp (-(n*(b-x))))

theorem continuous_interiorWeight (b : ℝ) (n : ℕ) : Continuous (interiorWeight b n) := by
  unfold interiorWeight
  fun_prop

theorem continuous_boundaryFlux (b : ℝ) (n : ℕ) : Continuous (boundaryFlux b n) := by
  unfold boundaryFlux
  fun_prop

theorem hasDerivAt_interiorWeight (b : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (interiorWeight b n) (boundaryFlux b n x) x := by
  have h₁ := (((hasDerivAt_id' x).const_mul (n : ℝ)).neg.exp).const_sub 1
  have h₂ := ((((hasDerivAt_id' x).const_sub b).const_mul (n : ℝ)).neg.exp).const_sub 1
  exact (h₁.fun_mul h₂).congr_deriv (by simp only [Pi.neg_apply, boundaryFlux]; ring)

theorem antitone_boundaryFlux (b : ℝ) (n : ℕ) : Antitone (boundaryFlux b n) := by
  intro x y hxy
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sub_le_sub (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy
    (Nat.cast_nonneg _)))) (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hxy _) (Nat.cast_nonneg _))))

theorem interiorWeight_mem {b x : ℝ} (hx : x ∈ Icc 0 b) (n : ℕ) :
    interiorWeight b n x ∈ Icc 0 1 := by
  have he (t : ℝ) (ht : 0 ≤ t) : 1 - Real.exp (-(n*t)) ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (Nat.cast_nonneg _) ht))), sub_le_self _ (Real.exp_pos _).le⟩
  have h := he x hx.1
  have h' := he (b-x) (sub_nonneg.mpr hx.2)
  exact ⟨mul_nonneg h.1 h'.1, (mul_le_of_le_one_right h.1 h'.2).trans h.2⟩

theorem tendsto_interiorWeight {b x : ℝ} (hx : x ∈ Ioo 0 b) :
    Tendsto (fun n => interiorWeight b n x) atTop (𝓝 1) := by
  have ht (t : ℝ) (h : 0 < t) :
      Tendsto (fun n : ℕ => 1 - Real.exp (-(n*t))) atTop (𝓝 1) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const h)
    simpa only [Function.comp_def, sub_zero] using he.const_sub (1 : ℝ)
  simpa only [one_mul, interiorWeight] using (ht x hx.1).mul (ht (b-x) (sub_pos.mpr hx.2))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
