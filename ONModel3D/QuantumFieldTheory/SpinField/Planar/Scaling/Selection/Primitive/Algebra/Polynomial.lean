module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Data.Nat.Choose.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Algebra.Coordinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Freely adjoining polynomial expressions closes an arbitrary
observation system under products and sums. Each control direction
extends uniquely as a derivation. All stationary jet representatives
extend by ordinary polynomial evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.ObservationRing

open MvPolynomial Selection.Terminal Selection.Projection Selection.Rank
open Selection.Linear Selection.Valuation

variable {ι α : Type} (T : Observation ι α)

def deriv (i : ι) : Derivation ℂ (MvPolynomial α ℂ) (MvPolynomial α ℂ) :=
  mkDerivation ℂ fun u => X (T.shift u i)

def free : Observation ι (MvPolynomial α ℂ) where
  seed := aeval T.seed
  shift p i := deriv T i p
  row i := X (T.row i)

def algebra : ObservationAlgebra (free T) where
  seed := aeval T.seed
  field := deriv T
  initial _ := rfl
  shift _ _ := rfl

theorem deriv_variable (u : α) (i : ι) : deriv T i (X u) = X (T.shift u i) :=
  mkDerivation_X _ _ _

variable [Fintype ι]

theorem free_lift (a : Arc ι) (z : α) : (free T).lift a (X z) = T.lift a z := by
  have hc : T.Controlled a (fun u => (free T).lift a (X u)) := by
    constructor
    · intro u
      rw [((free T).controlled a).1]
      exact aeval_X _ _
    intro u
    rw [((free T).controlled a).2]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (free T).lift a (deriv T i (X u)) * _ = _
    rw [deriv_variable]
  exact congrFun (hc.unique (T.controlled a)) z

theorem free_response (a : Arc ι) (i : ι) : (free T).response a i = T.response a i :=
  free_lift T a _

theorem free_includes (h : Includes T) : Includes (free T) := by
  intro p hp
  obtain ⟨z,hz⟩ := h p hp
  exact ⟨X z,fun a ha => (free_lift T a z).trans (hz a ha)⟩

theorem free_jets {F : ι → Formal ι} (h : JetReading F T) : JetReading F (free T) := by
  choose g hg using h
  let Y := aeval (R := ℂ) g
  intro p
  refine ⟨Y p,fun b hb n hn => ?_⟩
  obtain ⟨φ,hφ⟩ := lift_hom (algebra T) b
  have he : (readJet n).comp φ = ((readJet n).comp b).comp Y := by
    apply MvPolynomial.algHom_ext
    intro z
    rw [AlgHom.comp_apply,AlgHom.comp_apply,hφ,free_lift,show Y (X z) = g z from aeval_X _ _]
    change reduction n (T.lift b z) = reduction n (b (g z))
    rw [← sub_eq_zero,← map_sub,reduction_zero]
    intro l hl
    rw [map_sub,sub_eq_zero]
    exact hg z b hb l (fun i k hk => hn i k (hk.trans hl))
  have hi : reduction n (φ p) = reduction n (b (Y p)) := DFunLike.congr_fun he p
  rw [hφ,← sub_eq_zero,← map_sub,reduction_zero] at hi
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (hi n le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.ObservationRing
end

/-! Iterating the product rule at the initial point gives at most
two terms per derivative. Products of the two factorials are bounded
by the factorial of the total number of derivatives. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.ObservationRing

open MvPolynomial Selection.Terminal Selection.Branch

variable {ι α : Type} {T : Observation ι α}

def word (T : Observation ι α) (w : List ι) (p : MvPolynomial α ℂ) : ℂ :=
  (free T).seed (w.foldl (free T).shift p)

def ControlledGrowth (T : Observation ι α) (p : MvPolynomial α ℂ) : Prop :=
  ∃ c ≥ (1:ℝ), ∀ w, ‖word T w p‖ ≤ c^(w.length+1) * w.length.factorial

theorem word_add (T : Observation ι α) (w : List ι) (p q : MvPolynomial α ℂ) :
    word T w (p+q) = word T w p + word T w q := by
  induction w generalizing p q with
  | nil => exact map_add (aeval T.seed) _ _
  | cons i w ih =>
    change word T w (deriv T i (p+q)) = _
    rw [map_add,ih]
    rfl

theorem word_zero (T : Observation ι α) (w : List ι) : word T w 0 = 0 := by
  have h := word_add T w 0 0
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

theorem constant_growth (T : Observation ι α) (z : ℂ) : ControlledGrowth T (C z) := by
  let b := max 1 ‖z‖
  have hb : 1 ≤ b := le_max_left _ _
  have hb' := zero_lt_one.trans_le hb
  refine ⟨b,hb,fun w => ?_⟩
  cases w with
  | nil =>
    change ‖aeval T.seed (C z)‖ ≤ _
    simpa using (show ‖z‖ ≤ b from le_max_right _ _)
  | cons i w =>
    change ‖word T w (deriv T i (algebraMap ℂ (MvPolynomial α ℂ) z))‖ ≤ _
    rw [Derivation.map_algebraMap,word_zero,norm_zero]
    positivity

theorem variable_growth (h : Growth T) (z : α) : ControlledGrowth T (X z) := by
  have he (w : List ι) (z : α) : word T w (X z) = T.seed (w.foldl T.shift z) := by
    induction w generalizing z with
    | nil => exact aeval_X _ _
    | cons i w ih =>
      change word T w (deriv T i (X z)) = _
      rw [deriv_variable]
      exact ih _
  obtain ⟨b,hb,ht⟩ := h z
  refine ⟨max 1 b,le_max_left _ _,fun w => ?_⟩
  rw [he]
  exact (ht w).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hb.le (le_max_right _ _) _) (by positivity))

variable {p q : MvPolynomial α ℂ}

theorem ControlledGrowth.raise (hp : ControlledGrowth T p) (hq : ControlledGrowth T q) :
    ∃ c ≥ (1:ℝ), (∀ w, ‖word T w p‖ ≤ c^(w.length+1) * w.length.factorial) ∧
      ∀ w, ‖word T w q‖ ≤ c^(w.length+1) * w.length.factorial := by
  obtain ⟨b,hb,ht⟩ := hp
  obtain ⟨d,hd,hu⟩ := hq
  refine ⟨max b d,hb.trans (le_max_left _ _),fun w => (ht w).trans ?_,fun w => (hu w).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _)
      (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
    (Nat.cast_nonneg _)

theorem ControlledGrowth.add (hp : ControlledGrowth T p) (hq : ControlledGrowth T q) :
    ControlledGrowth T (p+q) := by
  obtain ⟨c,hc,ht,hu⟩ := hp.raise hq
  have hc0 := zero_lt_one.trans_le hc
  refine ⟨2*c,by linarith,fun w => ?_⟩
  rw [word_add]
  refine (norm_add_le _ _).trans ((add_le_add (ht w) (hu w)).trans ?_)
  rw [← two_mul,mul_pow,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  exact le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _)

private theorem product_bound (T : Observation ι α) (p q : MvPolynomial α ℂ)
    {c : ℝ} (hc : 0 < c) (ht : ∀ w, ‖word T w p‖ ≤ c^(w.length+1) * w.length.factorial)
    (hu : ∀ w, ‖word T w q‖ ≤ c^(w.length+1) * w.length.factorial)
    (w u v : List ι) :
    ‖word T w (u.foldl (free T).shift p * v.foldl (free T).shift q)‖ ≤
      2^w.length * c^(w.length+u.length+v.length+2) * (w.length+u.length+v.length).factorial := by
  induction w generalizing u v with
  | nil =>
    have h : (u.length.factorial:ℝ) * v.length.factorial ≤ (u.length+v.length).factorial := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add u.length v.length)
    have he : word T [] (u.foldl (free T).shift p * v.foldl (free T).shift q) =
        word T u p * word T v q := map_mul (aeval T.seed) _ _
    rw [he,norm_mul]
    refine (mul_le_mul (ht u) (hu v) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm,← pow_add,List.length_nil,pow_zero,one_mul,zero_add,
      show u.length+1+(v.length+1) = u.length+v.length+2 by omega]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  | cons i w ih =>
    let x := u.foldl (free T).shift p
    let y := v.foldl (free T).shift q
    change ‖word T w (deriv T i (x*y))‖ ≤ _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y,word_add]
    have h₁ := ih u (v ++ [i])
    have h₂ := ih (u ++ [i]) v
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton] at h₁ h₂
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [List.length_cons,show w.length+u.length+(v.length+1) =
      w.length+1+u.length+v.length by omega,show w.length+(u.length+1)+v.length =
      w.length+1+u.length+v.length by omega]
    exact le_of_eq (by ring)

theorem ControlledGrowth.mul (hp : ControlledGrowth T p) (hq : ControlledGrowth T q) :
    ControlledGrowth T (p*q) := by
  obtain ⟨c,hc,ht,hu⟩ := hp.raise hq
  have hc0 := zero_lt_one.trans_le hc
  refine ⟨2*c^2,by nlinarith,fun w => ?_⟩
  have h := product_bound T p q hc0 ht hu w [] []
  simp only [List.foldl_nil,List.length_nil,add_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [mul_pow,← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
    (pow_le_pow_right₀ hc (by omega)) (by positivity) (by positivity)

theorem free_growth (h : Growth T) : Growth (free T) := by
  intro p
  have hp : ControlledGrowth T p := by
    induction p using MvPolynomial.induction_on with
    | C a => exact constant_growth T a
    | add _ _ hp hq => exact hp.add hq
    | mul_X _ z hp => exact hp.mul (variable_growth h z)
  obtain ⟨c,hc,hp⟩ := hp
  exact ⟨c,zero_lt_one.trans_le hc,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.ObservationRing
end
