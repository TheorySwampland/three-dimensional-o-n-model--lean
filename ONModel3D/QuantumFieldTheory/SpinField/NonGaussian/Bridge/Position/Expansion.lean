module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Visit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace

/-! The coefficientwise sign in the folded expansion of `infrared/scale.md`.
A sine at each of two sites leaves a difference of orientation masses.
The common denominator of the angles is a freely integrated ghost site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position

open MeasureTheory StatisticalMechanics.PhaseDiagram XY

variable {I E : Type}

abbrev Angles (I : Type) := (I → Circle) × (I → Circle)

def word (l : List (I × I)) (z : I → Circle) : ℝ :=
  (l.map fun e => re (z e.1 / z e.2)).prod

theorem word_append (l m : List (I × I)) (z : I → Circle) :
    word (l ++ m) z = word l z * word m z := by
  rw [word,word,word,List.map_append,List.prod_append]

def tensor (l m : List (I × I)) : C(Angles I,ℝ) :=
  ⟨fun z => word l z.1 * word m z.2, ((continuous_orient_product l).comp continuous_fst).mul
    ((continuous_orient_product m).comp continuous_snd)⟩

theorem tensor_mul (l m u v : List (I × I)) :
    tensor l m * tensor u v = tensor (l ++ u) (m ++ v) := by
  ext z
  change word l z.1 * word m z.2 * (word u z.1 * word v z.2) =
    word (l ++ u) z.1 * word (m ++ v) z.2
  rw [word_append,word_append,mul_mul_mul_comm]

def sinePair (x y o : I) (z : I → Circle) : ℝ :=
  im (z x / z o) * im (z y / z o)

theorem continuous_sinePair (x y o : I) : Continuous (sinePair x y o) :=
  (continuous_im.comp ((continuous_apply x).div' (continuous_apply o))).mul
    (continuous_im.comp ((continuous_apply y).div' (continuous_apply o)))

variable [Fintype I]

theorem sinePair_nonneg (x y o : I) (l : List (I × I)) :
    0 ≤ ∫ z, sinePair x y o z * word l z ∂product I := by
  have hi (p : Charge I) : Integrable (fun z => re (p z) * word l z) (product I) :=
    ((continuous_re.comp (map_continuous p)).mul
      (continuous_orient_product l)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine nonneg_of_mul_nonneg_right (le_trans (sub_nonneg.mpr (orient_visit_le l x y o))
    (le_of_eq ?_)) zero_lt_two
  unfold orient
  unfold word at hi
  rw [← integral_sub (hi _) (hi _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← sub_mul]
  change (re (z x / z y) - re (z x * z y / (evaluation o ^ 2) z)) * word l z = _
  rw [ContinuousMonoidHom.pow_apply]
  change (re (z x / z y) - re (z x * z y / z o ^ 2)) * word l z = _
  rw [sq,← div_mul_div_comm,← div_div_div_cancel_right (z x) (z y) (z o),
    real_div,real_mul]
  unfold sinePair
  ring

def probe (p : Charge I) (x y o : I) (d : List (I × I)) : C(Angles I,ℝ) :=
  ⟨fun z => re (p z.1) * (sinePair x y o z.2 * word d z.2),
   ((continuous_re.comp (map_continuous p)).comp continuous_fst).mul
    (((continuous_sinePair x y o).mul (continuous_orient_product d)).comp continuous_snd)⟩

def read (p : Charge I) (x y o : I) (d : List (I × I)) : C(Angles I,ℝ) →L[ℝ] ℝ :=
  ReflectionKernel.functional ((product I).prod (product I)) (probe p x y o d)
    (ContinuousMap.id _)

theorem read_tensor_nonneg (p : Charge I) (x y o : I) (d l m : List (I × I)) :
    0 ≤ read p x y o d (tensor l m) := by
  refine (mul_nonneg (orient_nonneg l p) (sinePair_nonneg x y o (d ++ m))).trans_eq ?_
  rw [orient,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  change re (p z.1) * word l z.1 * (sinePair x y o z.2 * word (d ++ m) z.2) =
    re (p z.1) * (sinePair x y o z.2 * word d z.2) * (word l z.1 * word m z.2)
  rw [word_append]
  ring

variable [Fintype E] (c : E → ℝ) (l m : E → List (I × I))

def potential : C(Angles I,ℝ) := ∑ e, c e • tensor (l e) (m e)

omit [Fintype I] in
theorem potential_apply (z : Angles I) :
    potential c l m z = ∑ e, c e * (word (l e) z.1 * word (m e) z.2) := by
  rw [potential,ContinuousMap.sum_apply]
  rfl

theorem read_pow_nonneg (hc : ∀ e, 0 ≤ c e) (p : Charge I) (x y o : I)
    (d : List (I × I)) (n : ℕ) (u v : List (I × I)) :
    0 ≤ read p x y o d (tensor u v * potential c l m ^ n) := by
  induction n generalizing u v with
  | zero =>
    rw [pow_zero (potential _ _ _),mul_one]
    exact read_tensor_nonneg p x y o d u v
  | succ n ih =>
    rw [pow_succ' (potential _ _ _) n,← mul_assoc]
    nth_rw 1 [potential]
    rw [Finset.mul_sum,Finset.sum_mul,map_sum]
    refine Finset.sum_nonneg fun e _ => ?_
    rw [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,tensor_mul]
    exact mul_nonneg (hc _) (ih _ _)

/-- The two ordered bond lists in each term may have different lengths.
This includes the square of a single cosine on a self-reflected bond. -/
theorem integral_exp_nonneg (hc : ∀ e, 0 ≤ c e) (p : Charge I) (x y o : I)
    (d : List (I × I)) :
    0 ≤ ∫ z, probe p x y o d z * Real.exp (potential c l m z)
      ∂(product I).prod (product I) := by
  have hn : tensor ([] : List (I × I)) [] = 1 := by
    ext z
    change (1:ℝ) * 1 = 1
    exact one_mul _
  have hs := (read p x y o d).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (potential c l m))
  have hpos (n : ℕ) :
      0 ≤ (read p x y o d) (((n.factorial:ℝ)⁻¹) • potential c l m ^ n) := by
    rw [map_smul,smul_eq_mul]
    have h := read_pow_nonneg c l m hc p x y o d n [] []
    rw [hn,one_mul] at h
    exact mul_nonneg (by positivity) h
  have h := (hpos 0).trans (le_hasSum hs 0 fun n _ => hpos n)
  simp_rw [← Laplace.exp_apply]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position
end
