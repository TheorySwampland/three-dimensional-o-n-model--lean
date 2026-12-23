module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Word
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Residual

/-! The readings of one path and two marks. Only the two neutral choices of signs contribute, and charge conjugation exchanges them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open Occupation (double)
open Sector (residual residual_comm)
open Signed (word signed signed_zero signed_nil legs joint_words)
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {g : Graph I E} {w : I → ℝ} {W : Bool → I → ℝ}

omit [DecidableEq I] in
theorem bool_average (W : Bool → I → ℝ) (F : (Bool → I) → ℝ) : Panel.average W Finset.univ F =
    ∑ x, W true x*∑ y, W false y*F fun j => cond j x y := by
  rw [Panel.average,← (Equiv.boolArrowEquivProd I).symm.sum_comp,Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : (Equiv.boolArrowEquivProd I).symm (y,x) = fun j => cond j x y := by
    funext j; cases j <;> rfl
  rw [e,Fintype.prod_bool]
  simp only [Panel.weight,Finset.mem_univ,ite_true,Bool.cond_true,Bool.cond_false]
  ring

theorem bool_subsets : (Finset.univ : Finset Bool).powerset = {∅,{true},{false},Finset.univ} := by decide

/-- The reading of a path with two marks. -/
theorem pair_words (g : Graph I E) (w : I → ℝ) (W : Bool → I → ℝ) : Panel.mixed g w 1 W Finset.univ 1 =
    (∑ x, W true x*∑ y, W false y*∑ i, w i*∑ j, w j*residual g 1 (Pi.single i 1+double y) (Pi.single j 1+double x))/2 := by
  have h := joint_words g w 1 W Finset.univ 1
  have hp : Probe.pairing 1 = 2 := by simp [Probe.pairing]
  have hz (c : ℕ) (hc : c ∈ Finset.range 3) (V : Finset Bool) (hv : c+2*V.card ≠ 2-c+2*(Finset.univ \ V).card) :
      word g (.replicate c w) (.replicate (2-c) w) W Finset.univ V 1 = 0 := by
    have he (Y : Bool → I) : signed g (.replicate c w) (.replicate (2-c) w) (Probe.doubled Y V) (Probe.doubled Y (Finset.univ \ V)) 1 = 0 :=
      signed_zero _ _ _ _ (by rw [Signed.sum_doubled,Signed.sum_doubled,List.length_replicate,List.length_replicate]; exact hv)
    simp only [word,Panel.average,he,mul_zero,Finset.sum_const_zero]
  have e (V : Finset Bool) (x y : I) (p n : I → ℕ) (h₁ : Probe.doubled (fun j => cond j x y) V = p)
      (h₂ : Probe.doubled (fun j => cond j x y) (Finset.univ \ V) = n) :
      signed g [w] [w] (Probe.doubled (fun j => cond j x y) V) (Probe.doubled (fun j => cond j x y) (Finset.univ \ V)) 1 =
        ∑ i, w i*∑ j, w j*residual g 1 (Pi.single i 1+p) (Pi.single j 1+n) := by
    rw [h₁,h₂]
    simp only [signed,legs,zero_add]
  have e₁ : word g [w] [w] W Finset.univ {false} 1 = ∑ x, W true x*∑ y, W false y*∑ i, w i*∑ j, w j *
      residual g 1 (Pi.single i 1+double y) (Pi.single j 1+double x) := by
    rw [word,bool_average]
    refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun y _ => congrArg _ ?_)
    refine e {false} x y _ _ (by simp [Probe.doubled]) ?_
    rw [show (Finset.univ \ {false} : Finset Bool) = {true} by decide]
    simp [Probe.doubled]
  have e₂ : word g [w] [w] W Finset.univ {true} 1 = ∑ x, W true x*∑ y, W false y*∑ i, w i*∑ j, w j *
      residual g 1 (Pi.single i 1+double y) (Pi.single j 1+double x) := by
    rw [word,bool_average]
    refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun y _ => congrArg _ ?_)
    refine (e {true} x y (double x) (double y) (by simp [Probe.doubled]) ?_).trans ?_
    · rw [show (Finset.univ \ {true} : Finset Bool) = {false} by decide]
      simp [Probe.doubled]
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [residual_comm]
      ring
  rw [bool_subsets,hp] at h
  have hd : ({∅,{true},{false},Finset.univ} : Finset (Finset Bool)).sum (fun V => ∑ c ∈ Finset.range (2*1+1), ((2*1).choose c : ℝ) *
      word g (.replicate c w) (.replicate (2*1-c) w) W Finset.univ V 1) =
        2*word g [w] [w] W Finset.univ {true} 1+2*word g [w] [w] W Finset.univ {false} 1 := by
    rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [show 2*1+1 = 3 from rfl,show 2*1 = 2 from rfl,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    rw [hz 0 (by decide) ∅ (by decide),hz 1 (by decide) ∅ (by decide),hz 2 (by decide) ∅ (by decide),
      hz 0 (by decide) {true} (by decide),hz 2 (by decide) {true} (by decide),
      hz 0 (by decide) {false} (by decide),hz 2 (by decide) {false} (by decide),
      hz 0 (by decide) Finset.univ (by decide),hz 1 (by decide) Finset.univ (by decide),hz 2 (by decide) Finset.univ (by decide)]
    simp
  rw [hd,e₁,e₂] at h
  simp only [Finset.card_univ,Fintype.card_bool] at h
  linarith only [h]

/-- The reading of two marks alone. -/
theorem ring_words (g : Graph I E) (W : Bool → I → ℝ) : Panel.background g W Finset.univ 1 =
    (∑ x, W true x*∑ y, W false y*residual g 1 (double y) (double x))/2 := by
  have hz (p n : I → ℕ) (h : ∑ i, p i ≠ ∑ i, n i) : residual g 1 p n = 0 := by
    rw [← signed_nil]
    exact signed_zero _ _ _ _ (by simpa using h)
  have hd (x : I) : ∑ i, double x i = 2 := by
    simp [double,Occupation.unit,Finset.sum_add_distrib]
  rw [Panel.background,bool_average,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_div_assoc,Finset.sum_div]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  rw [mul_div_assoc]
  refine congrArg _ ?_
  rw [Probe.harmonic,Probe.signs,bool_subsets,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton,show (Finset.univ \ ∅ : Finset Bool) = Finset.univ by decide,
    show (Finset.univ \ {true} : Finset Bool) = {false} by decide,show (Finset.univ \ {false} : Finset Bool) = {true} by decide,
    show (Finset.univ \ Finset.univ : Finset Bool) = ∅ by decide]
  simp only [Probe.doubled,Finset.sum_empty,Finset.sum_singleton,Fintype.sum_bool,Bool.cond_true,Bool.cond_false,zero_add,
    Finset.card_univ,Fintype.card_bool]
  rw [hz 0 (double x+double y) (by simp [Finset.sum_add_distrib,hd]),hz (double x+double y) 0 (by simp [Finset.sum_add_distrib,hd]),
    residual_comm g 1 (double x) (double y)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
