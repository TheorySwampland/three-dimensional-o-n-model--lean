module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Definition
import Mathlib.MeasureTheory.Integral.Prod

/-! Continuous observables and the positive functional of the two
independent finite graphs. Its normalizing factor is independent of
the signed vertical dose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram

variable {I E : Type}

theorem continuous_spin (i : Bool × I) :
    Continuous (fun s : Sample I => spin s i) := by
  rcases i with ⟨(_|_),i⟩
  · exact continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)
  · exact continuous_subtypeVal.comp ((continuous_apply i).comp continuous_fst)

theorem continuous_folded (i : Bool × I) :
    Continuous (fun s : Sample I => folded s i) := by
  rcases i with ⟨(_|_),i⟩
  · exact continuous_const.mul ((continuous_spin (true,i)).sub (continuous_spin (false,i)))
  · exact (continuous_spin (true,i)).add (continuous_spin (false,i))

theorem continuous_overlap (i : I) :
    Continuous (fun s : Sample I => overlap s i) :=
  continuous_const.mul (XY.continuous_re.comp
    (((continuous_apply i).comp continuous_fst).div' ((continuous_apply i).comp continuous_snd)))

theorem continuous_word {X J : Type} [TopologicalSpace X] {f : X → J → ℂ}
    (h : ∀ j, Continuous fun x => f x j) (p n : List J) :
    Continuous (fun x => word (f x) p n) := by
  have hp (l : List J) : Continuous (fun x => (l.map (f x)).prod) := by
    induction l with
    | nil => exact continuous_const
    | cons a l ih => exact (h a).mul ih
  exact Complex.continuous_re.comp ((hp p).mul (Complex.continuous_conj.comp (hp n)))

@[simp] theorem word_nil {J : Type} (f : J → ℂ) : word f [] [] = 1 := by
  simp [word]

variable [Fintype I]

theorem continuous_tilt (v : I → ℝ) : Continuous (tilt v) :=
  (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_overlap i)).rexp

theorem tilt_pos (v : I → ℝ) (s : Sample I) : 0 < tilt v s := Real.exp_pos _

@[simp] theorem tilt_zero (s : Sample I) : tilt 0 s = 1 := by
  simp [tilt]

variable [Fintype E] (g : Graph I E) {F G : Sample I → ℝ}

def weight (s : Sample I) : ℝ :=
  XY.angleWeight g.charge g.coupling 1 s.1 * XY.angleWeight g.charge g.coupling 1 s.2

omit [Fintype I] in
theorem continuous_weight : Continuous (weight g) :=
  ((XY.continuous_angleWeight _ _ _).comp continuous_fst).mul
    ((XY.continuous_angleWeight _ _ _).comp continuous_snd)

omit [Fintype I] in
theorem weight_pos (s : Sample I) : 0 < weight g s :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem mean_eq (F : Sample I → ℝ) : mean g F =
    (∫ s, F s * weight g s ∂(XY.product I).prod (XY.product I)) / vacuum g 1 ^ 2 := rfl

theorem integrable_weighted (hF : Continuous F) :
    Integrable (fun s => F s * weight g s) ((XY.product I).prod (XY.product I)) :=
  (hF.mul (continuous_weight g)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mean_nonneg (h : ∀ s, 0 ≤ F s) : 0 ≤ mean g F :=
  div_nonneg (integral_nonneg fun s => mul_nonneg (h s) (weight_pos g s).le) (sq_nonneg _)

theorem mean_pos (hF : Continuous F) (h : ∀ s, 0 < F s) : 0 < mean g F := by
  rw [mean_eq]
  refine div_pos ?_ (pow_pos (vacuum_pos g _) _)
  have hp (s) := mul_pos (h s) (weight_pos g s)
  rw [integral_pos_iff_support_of_nonneg (fun s => (hp s).le) (integrable_weighted g hF),
    Set.eq_univ_of_forall (s := Function.support (fun s => F s * weight g s))
      (fun s => (hp s).ne'),measure_univ]
  exact zero_lt_one

theorem mean_mono (hF : Continuous F) (hG : Continuous G) (h : ∀ s, F s ≤ G s) :
    mean g F ≤ mean g G :=
  div_le_div_of_nonneg_right
    (integral_mono (integrable_weighted g hF) (integrable_weighted g hG)
      (fun s => mul_le_mul_of_nonneg_right (h s) (weight_pos g s).le)) (sq_nonneg _)

theorem mean_add (hF : Continuous F) (hG : Continuous G) :
    mean g (fun s => F s + G s) = mean g F + mean g G := by
  simp only [mean_eq,add_mul,integral_add (integrable_weighted g hF)
    (integrable_weighted g hG),add_div]

theorem mean_sub (hF : Continuous F) (hG : Continuous G) :
    mean g (fun s => F s - G s) = mean g F - mean g G := by
  simp only [mean_eq,sub_mul,integral_sub (integrable_weighted g hF)
    (integrable_weighted g hG),sub_div]

theorem mean_const_mul (c : ℝ) (F : Sample I → ℝ) :
    mean g (fun s => c * F s) = c * mean g F := by
  simp only [mean_eq,mul_assoc,integral_const_mul,mul_div_assoc]

theorem mean_mul_const (c : ℝ) (F : Sample I → ℝ) :
    mean g (fun s => F s * c) = mean g F * c := by
  simp only [mul_comm _ c,mean_const_mul]

theorem mean_finsetSum {J : Type} (t : Finset J) (F : J → Sample I → ℝ)
    (h : ∀ j ∈ t, Continuous (F j)) :
    mean g (fun s => ∑ j ∈ t, F j s) = ∑ j ∈ t, mean g (F j) := by
  simp only [mean_eq,Finset.sum_mul,integral_finsetSum _ (fun j hj =>
    integrable_weighted g (h j hj)),Finset.sum_div]

@[simp] theorem mean_one : mean g (fun _ => 1) = 1 := by
  simp only [mean,one_mul,integral_prod_mul]
  rw [vacuum,Graph.weaken_one,sq]
  exact div_self (mul_pos (XY.partition_pos _ _ _) (XY.partition_pos _ _ _)).ne'

@[simp] theorem mean_const (c : ℝ) : mean g (fun _ => c) = c := by
  simpa only [mul_one,mean_one] using mean_const_mul g c (fun _ => 1)

theorem mass_mean (v : I → ℝ) : mass g v = mean g (tilt v) := by
  simp only [mass,physical,word_nil,one_mul]

theorem mass_pos (v : I → ℝ) : 0 < mass g v := by
  rw [mass_mean]
  exact mean_pos g (continuous_tilt v) (tilt_pos v)

@[simp] theorem mass_zero : mass g 0 = 1 := by
  rw [mass_mean,show tilt (0 : I → ℝ) = fun _ => 1 from funext tilt_zero,mean_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
end
