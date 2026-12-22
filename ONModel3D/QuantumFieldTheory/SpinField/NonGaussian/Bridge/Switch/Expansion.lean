module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Basic

/-! The two orientation factors of `switch/identity.md`, (1), expanded
by total number of labelled copies. A letter contributes one cosine
in each variable. Ordering the copies gives a single factorial in the
exponential series, including for repeated occurrences of one bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY DotKernel

section

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

private def pair (L M : C(X,ℝ) →L[ℝ] ℝ) : C(X,C(X,ℝ)) →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.compLeftContinuous ℝ X M)

private theorem pair_one (L M : C(X,ℝ) →L[ℝ] ℝ) : pair L M 1 = L 1 * M 1 := by
  have he : ContinuousLinearMap.compLeftContinuous ℝ X M 1 = M 1 • (1 : C(X,ℝ)) := by
    ext x
    change M 1 = M 1 * 1
    rw [mul_one]
  rw [pair,ContinuousLinearMap.comp_apply,he,map_smul,smul_eq_mul,mul_comm]

private theorem pair_rankOne_mul (L M : C(X,ℝ) →L[ℝ] ℝ) (f : C(X,ℝ)) (K : C(X,C(X,ℝ))) :
    pair L M (rankOne f * K) = pair (weighted L f) (weighted M f) K := by
  rw [pair,pair,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,weighted_apply]
  apply congrArg L
  ext x
  change M ((f x • f) * K x) = f x * M (f * K x)
  rw [smul_mul_assoc,map_smul,smul_eq_mul]

end

variable {I E : Type}

private def letter (b : I × I) : C(I → Circle,ℝ) :=
  realTest (evaluation b.1 / evaluation b.2) 1

private def word : List (I × I) → C(I → Circle,ℝ)
  | [] => 1
  | b :: l => letter b * word l

private theorem word_apply (l : List (I × I)) (z : I → Circle) :
    word l z = (l.map (fun e => re (z e.1 / z e.2))).prod := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [word,ContinuousMap.mul_apply,ih,List.map_cons,List.prod_cons]
    change re (z b.1 / z b.2 * 1) * _ = _
    rw [mul_one]

private theorem weighted_word (L : C(I → Circle,ℝ) →L[ℝ] ℝ) (l : List (I × I)) (b : I × I) :
    weighted (weighted L (word l)) (letter b) = weighted L (word (b :: l)) := by
  apply ContinuousLinearMap.ext
  intro f
  rw [weighted_apply,weighted_apply,weighted_apply,word,mul_assoc (letter b),
    mul_left_comm (word l)]

variable [Fintype E] (g : Graph I E) (J : E → ℝ)

/-- Total weight at fixed order, with one label per step. The factor two
compensates for the one half in each of the two cosine expansions. -/
def layer (F : List (I × I) → ℝ) : ℕ → List (I × I) → ℝ
  | 0, l => F l
  | n+1, l => ∑ e, (2 * J e) * layer F n ((g.left e, g.right e) :: l)

private theorem gram_eq (hJ : ∀ e, 0 ≤ J e) :
    gram (feature g.charge J J 1) =
      ∑ e, (2 * J e) • rankOne (letter (g.left e, g.right e)) := by
  ext z w
  rw [gram_apply,Fintype.sum_prod_type,ContinuousMap.sum_apply,ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [feature_dot g.charge hJ (fun _ => le_rfl)]
  change J e * re (g.charge e (z / w)) + J e * re (g.charge e (z * w) * (1 * 1)) =
    (2 * J e) * (re (g.charge e z * 1) * re (g.charge e w * 1))
  simp only [map_div,map_mul,mul_one,real_div,real_mul]
  ring

private theorem layer_eq (hJ : ∀ e, 0 ≤ J e) (L M : C(I → Circle,ℝ) →L[ℝ] ℝ)
    (n : ℕ) (l : List (I × I)) :
    pair (weighted L (word l)) (weighted M (word l)) (gram (feature g.charge J J 1) ^ n) =
      layer g J (fun w => L (word w) * M (word w)) n l := by
  induction n generalizing l with
  | zero =>
    rw [pow_zero (gram _),pair_one,weighted_apply,weighted_apply,mul_one,layer]
  | succ n ih =>
    rw [pow_succ' (gram _) n]
    nth_rw 1 [gram_eq g J hJ]
    rw [Finset.sum_mul,map_sum,layer]
    apply Finset.sum_congr rfl
    intro e _
    rw [smul_mul_assoc,map_smul,smul_eq_mul,pair_rankOne_mul,weighted_word,weighted_word,ih]

variable [Fintype I]

private def read (p : Charge I) : C(I → Circle,ℝ) →L[ℝ] ℝ :=
  ReflectionKernel.functional (product I) (realTest p 1) (ContinuousMap.id _)

theorem hasSum_coefficient_product (hJ : ∀ e, 0 ≤ J e) (p r : Charge I) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * layer g J
      (fun l => orient l (p*r) * orient l (r/p)) n [])
      (coefficient g.charge J p * coefficient g.charge J r) := by
  have hr (s : Charge I) (l : List (I × I)) :
      read s (word l) = orient l s := by
    change (∫ z, re (s z * 1) * word l z ∂product I) = _
    simp only [word_apply,orient,mul_one]
  have hn (L : C(I → Circle,ℝ) →L[ℝ] ℝ) : weighted L (word []) = L := by
    apply ContinuousLinearMap.ext
    intro f
    rw [weighted_apply,word,one_mul]
  have hs := (pair (weighted (read (p*r)) (word [])) (weighted (read (r/p)) (word []))).hasSum
    (exponential_series 1 (feature g.charge J J 1))
  simp only [map_smul,smul_eq_mul,one_pow,mul_one,layer_eq g J hJ,hr] at hs
  rw [hn,hn] at hs
  have he : pair (read (p*r)) (read (r/p)) (exponential 1 (feature g.charge J J 1)) =
      ReflectionKernel.integral (product I) 1 (feature g.charge J J 1) (feature g.charge J J 1)
        (realTest (p*r) 1) (realTest (r/p) 1) :=
    ReflectionKernel.pairing_functional (product I) 1 (feature g.charge J J 1)
      (realTest (p*r) 1) (realTest (r/p) 1) (ContinuousMap.id _) (ContinuousMap.id _)
  rwa [he,gram_entry g.charge hJ] at hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch
end
