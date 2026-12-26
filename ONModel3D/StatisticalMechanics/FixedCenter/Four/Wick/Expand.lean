module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Source

/-! Read the first two moments and the defect of a zero-field axis as sums over endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable {d : V → ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
  {G : V × Fin N → V × Fin N → ℝ}

variable {f g : (V → SpinSpace N) → ℝ} {w : V → ℝ} {b : Fin N}


omit [DecidableEq V] in
theorem first_eq (hf : Continuous f) (b : Fin N) (w : V → ℝ) :
    first J h b w f = ∑ i, w i * mass J h (fun y => f y * y i b) 1 := by
  have h1 (i) : Continuous fun y => f y * y i b := hf.mul (Pair.smooth i b).continuous
  have he : (fun y => f y * readout b w y) = fun y => ∑ i, w i * (f y * y i b) := by
    ext y
    simp only [readout, mul_sum, mul_left_comm (f y)]
  rw [first,he,mass,shell_sum _ (fun i => (h1 i).const_mul (w i))]
  simp only [shell_const_mul,mass]

omit [DecidableEq V] in
theorem second_eq (hf : Continuous f) (b : Fin N) (w : V → ℝ) :
    mass J h (fun y => f y * readout b w y ^ 2) 1 =
      ∑ i, w i * ∑ j, w j * mass J h (fun y => f y * y i b * y j b) 1 := by
  have h1 : (fun y => f y * readout b w y ^ 2) =
      fun y => f y * readout b w y * readout b w y := by ext; ring
  rw [h1]
  refine (first_eq (hf.mul (continuous_readout b w)) b w).trans (sum_congr rfl fun i _ => ?_)
  have he : (fun y => f y * readout b w y * y i b) =
      fun y => f y * y i b * readout b w y := by ext; ring
  simp only [Pi.mul_apply]
  rw [he]
  exact congrArg (w i * ·) (first_eq (hf.mul (Pair.smooth i b).continuous) b w)

theorem defect_eq (hf : Continuous f) (b : Fin N) (w : V → ℝ) :
    defect J h b w f = ∑ i, w i * ∑ j, w j *
      (mass J h (fun y => f y * y i b * y j b) 1 - through J h f i j 1) := by
  rw [defect,second_eq hf]
  simp only [marked,mul_sub,sum_sub_distrib]

variable (hJ : ∀ x y, J x y = J y x) (hf : ContDiff ℝ 1 f)
  (hb : Pair.Flat b f) (hB : ∀ i, h i b = 0)
include hJ hf hb hB

theorem first_zero (w : V → ℝ) : first J h b w f = 0 := by
  rw [first_eq hf.continuous]
  simp only [Pair.one hJ hf hb,hB,zero_mul,sum_const_zero,mul_zero]

theorem defect_zero (w : V → ℝ) : defect J h b w f = 0 := by
  rw [defect_eq hf.continuous]
  simp only [Pair.two hJ hf hb hB,sub_self,mul_zero,sum_const_zero]

theorem defect_pair (w : V → ℝ) (i j : V) :
    defect J h b w (fun y => f y * y i b * y j b) = 2 * Bridge.M J h f b w i j := by
  have hc := Pair.continuous_pair hf.continuous i j b
  rw [defect_eq hc]
  have e (k l : V) := Pair.four hJ hf hb hB i j k l 1
  have e₀ (k l : V) := Pair.braid hJ hf hb hB i j k l 1
  simp only [e,← e₀,Bridge.M]
  have h1 (x y z : ℝ) : x+y+z-x = y+z := by ring
  simp only [h1,mul_add,sum_add_distrib,two_mul]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [mul_left_comm]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
