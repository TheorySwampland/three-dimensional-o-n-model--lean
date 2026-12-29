module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Expand two real observations in magnetic charges without merging
their labels. Subtracting the two separate expectations leaves only
the connected reading of each choice of signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Critical Collision MeasureTheory
open FirstZero (Label RegularLaw table)
open FirstZero.Ball (RealWord)
open Stress.Fusion.Cartesian (coord)
open scoped ComplexConjugate

variable {m n : ℕ} {μ : FieldLaw 2}

def slots (s : Fin n → Bool) (b : Bool) : List (Fin n) :=
  (Finset.univ.filter fun i => s i = b).toList

theorem mem_slots (s : Fin n → Bool) (b : Bool) (i : Fin n) :
    i ∈ slots s b ↔ s i = b := by simp [slots]

theorem slot_sum (s : Fin n → Bool) (b : Bool) :
    (slots s b).length + (slots s (!b)).length = n := by
  have hf (i) : s i = (!b) ↔ ¬s i = b := by cases b <;> cases s i <;> decide
  simpa [slots,hf] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => s i = b)

def coef (l : Fin n → Fin 2) (s : Fin n → Bool) : ℂ := ∏ i, coord (l i) (s i)

private def term (s : Fin n → Bool) (f : Fin n → Label) (ω : Field 2) :=
  let a := fun i => magnetic ω (f i).val
  ((slots s true).map a).prod * conj ((slots s false).map a).prod

private theorem component (l : Fin 2) (f : RealTest) (ω : Field 2) :
    (ω (componentTest l f) : ℂ) =
      ∑ b : Bool, coord l b * (if b then magnetic ω f else conj (magnetic ω f)) := by
  fin_cases l <;> rw [Fintype.sum_bool] <;> apply Complex.ext <;>
    norm_num [coord,magnetic,div_eq_mul_inv] <;> ring_nf <;> rfl

private theorem expand (l : Fin n → Fin 2) (f : Fin n → Label) (ω : Field 2) :
    ((∏ i, ω (componentTest (l i) (f i).val) : ℝ) : ℂ) = ∑ s, coef l s * term s f ω := by
  rw [Complex.ofReal_prod]
  simp only [component,Fintype.prod_sum,Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun s _ => congrArg (_ * ·) ?_
  simp only [Finset.prod_ite,term,slots,Finset.prod_map_toList,map_prod,Bool.not_eq_true]

private theorem int_term (h : HasProducts μ) (s : Fin n → Bool) (f : Fin n → Label) :
    Integrable (term s f) μ.toMeasure := by
  unfold term
  simpa only [List.map_map,Function.comp_def] using!
    integrable_word h ((slots s true).map fun i => (f i).val)
      ((slots s false).map fun i => (f i).val)

private theorem term_eq (s : Fin n → Bool) (f : Fin n → Label) (μ : FieldLaw 2) :
    (∫ ω, term s f ω ∂μ.toMeasure) =
      table μ ((slots s true).map f) ((slots s false).map f) := by
  simp only [table,moment,term,List.map_map,Function.comp_def]

private theorem term_mul (s : Fin n → Bool) (t : Fin m → Bool) (f : Fin n → Label)
    (g : Fin m → Label) (ω : Field 2) :
    term s f ω * term t g ω =
      let P := (slots s true).map f ++ (slots t true).map g
      let N := (slots s false).map f ++ (slots t false).map g
      ((P.map Subtype.val).map (magnetic ω)).prod *
        conj ((N.map Subtype.val).map (magnetic ω)).prod := by
  simp only [term,List.map_append,List.prod_append,List.map_map,map_mul,Function.comp_def]
  ring

private theorem single (h : HasProducts μ) (l : Fin n → Fin 2) (f : Fin n → Label) :
    (RealWord μ l (fun i => (f i).val) : ℂ) = ∑ s, coef l s *
      table μ ((slots s true).map f) ((slots s false).map f) := by
  rw [RealWord,mixedMoment,← integral_complex_ofReal]
  simp_rw [expand]
  rw [integral_finsetSum _ (fun s _ => (int_term h s f).const_mul _)]
  simp only [integral_const_mul,term_eq]

private theorem joint (h : HasProducts μ) (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    (f : Fin n → Label) (g : Fin m → Label) :
    (RealWord μ (Fin.append k l) (Fin.append (fun i => (g i).val) (fun i => (f i).val)) : ℂ) =
      ∑ s, ∑ t, (coef l s * coef k t) *
        table μ ((slots s true).map f ++ (slots t true).map g)
          ((slots s false).map f ++ (slots t false).map g) := by
  let X (s : Fin n → Bool) (t : Fin m → Bool) (ω : Field 2) :=
    (coef l s * coef k t) * (term s f ω * term t g ω)
  have hi (s t) : Integrable (X s t) μ.toMeasure := by
    refine Integrable.const_mul ?_ _
    simp_rw [term_mul]
    exact integrable_word h _ _
  rw [RealWord,mixedMoment,← integral_complex_ofReal]
  have he (ω : Field 2) :
      ((∏ i, ω (componentTest ((Fin.append k l : Fin (m+n) → Fin 2) i)
        (Fin.append (fun i => (g i).val) (fun i => (f i).val) i)) : ℝ) : ℂ) =
        ∑ s, ∑ t, X s t ω := by
    rw [Fin.prod_univ_add,Complex.ofReal_mul,mul_comm]
    simp only [Fin.append_left,Fin.append_right]
    rw [expand l f ω,expand k g ω,Finset.sum_mul]
    simp only [Finset.mul_sum,X]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  erw [integral_congr_ae (μ := μ.toMeasure) (Filter.Eventually.of_forall he)]
  rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ fun t _ => hi s t)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ (fun t _ => hi s t)]
  simp only [X,term_mul,integral_const_mul,table,moment]

def mixed (μ : FieldLaw 2) (f : Fin n → Label) (g : Fin m → Label)
    (l : Fin n → Fin 2) (k : Fin m → Fin 2) : ℝ :=
  RealWord μ (Fin.append k l) (Fin.append (fun i => (g i).val) (fun i => (f i).val)) -
    RealWord μ l (fun i => (f i).val) * RealWord μ k (fun i => (g i).val)

def signed (μ : FieldLaw 2) (f : Fin n → Label) (g : Fin m → Label)
    (s : Fin n → Bool) (t : Fin m → Bool) (b : Bool) : ℝ :=
  let p := (slots s b).map f
  let n' := (slots s (!b)).map f
  let a := (slots t b).map g
  let d := (slots t (!b)).map g
  (table μ (p ++ a) (n' ++ d)).re - (table μ p n').re * (table μ a d).re

private theorem real_factor (h : RegularLaw μ) (c : ℂ) (p n a b : List Label) :
    (c * table μ (p ++ a) (n ++ b) - c * (table μ p n * table μ a b)).re =
      c.re * ((table μ (p ++ a) (n ++ b)).re -
        (table μ p n).re * (table μ a b).re) := by
  rw [h.stable.symmetric.real p n,h.stable.symmetric.real a b,
    h.stable.symmetric.real (p ++ a) (n ++ b),← Complex.ofReal_mul]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,mul_sub]

theorem expansion (h : RegularLaw μ) (f : Fin n → Label) (g : Fin m → Label)
    (l : Fin n → Fin 2) (k : Fin m → Fin 2) :
    mixed μ f g l k =
      ∑ s, ∑ t, (coef l s * coef k t).re * signed μ f g s t true := by
  rw [← Complex.ofReal_re (mixed μ f g l k),mixed,Complex.ofReal_sub,Complex.ofReal_mul,
    joint h.products,single h.products,single h.products]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [mul_mul_mul_comm (coef l s) _ (coef k t)]
  exact real_factor h _ _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
end
