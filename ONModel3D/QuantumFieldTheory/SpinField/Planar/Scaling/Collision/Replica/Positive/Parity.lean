module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Definition

/-! Parity of the difference angles. Independent coordinate reflections
preserve the overlap and reverse one of the two real components at one
site. An odd multiplicity therefore gives zero, even under a signed
vertical action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Positive

open MeasureTheory StatisticalMechanics.PhaseDiagram XY

variable {I : Type}

def coord (z : I → Circle) : Bool × I → ℝ
  | (true,i) => 2 * re (z i)
  | (false,i) => 2 * im (z i)

def profile (z : I → Circle) (i : I) : ℝ := 2 * re (z i * z i)

def monomial (z : I → Circle) (l : List (Bool × I)) : ℝ := (l.map (coord z)).prod

theorem continuous_profile : Continuous (profile (I := I)) :=
  continuous_pi fun i => continuous_const.mul
    (continuous_re.comp ((continuous_apply i).mul (continuous_apply i)))

theorem continuous_monomial (l : List (Bool × I)) :
    Continuous fun z => monomial z l := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    rcases a with ⟨(_|_),i⟩
    · exact (continuous_const.mul (continuous_im.comp (continuous_apply i))).mul ih
    · exact (continuous_const.mul (continuous_re.comp (continuous_apply i))).mul ih

private theorem reflection [Fintype I] [DecidableEq I] (k : Bool × I) :
    ∃ T : (I → Circle) → I → Circle, MeasurePreserving T (product I) (product I) ∧
      (∀ z, profile (T z) = profile z) ∧
      ∀ z j, coord (T z) j = if j = k then -coord z j else coord z j := by
  rcases k with ⟨b,i⟩
  let f (j : I) (w : Circle) := if j = i then
    (if b then (-1 : Circle) else 1) * w⁻¹ else w
  have hi : MeasurePreserving (fun w : Circle => w⁻¹) uniform uniform :=
    MonoidHom.measurePreserving (f := invMonoidHom (α := Circle))
      continuous_inv (Function.Involutive.surjective inv_inv) rfl
  refine ⟨fun z j => f j (z j), measurePreserving_pi _ _ (f := f) ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · simp only [f,hj,ite_true]
      exact (measurePreserving_mul_left uniform _).comp hi
    · simp only [f,hj,ite_false]
      exact MeasurePreserving.id uniform
  · intro z
    funext j
    by_cases hj : j = i
    · cases b <;> simp [profile,f,hj,re]
    · simp [profile,f,hj]
  · rintro z ⟨c,j⟩
    by_cases hj : j = i
    · cases b <;> cases c <;> simp [coord,f,hj,re,im]
    · cases c <;> simp [coord,f,hj]

private theorem monomial_reflect [DecidableEq I] (k : Bool × I) {z w : I → Circle}
    (h : ∀ j, coord w j = if j = k then -coord z j else coord z j)
    (l : List (Bool × I)) :
    monomial w l = (-1 : ℝ) ^ l.count k * monomial z l := by
  induction l with
  | nil => simp [monomial]
  | cons j l ih =>
    change coord w j * monomial w l = _ * (coord z j * monomial z l)
    rw [h,ih]
    by_cases hj : j = k
    · rw [ite_eq_left hj,hj,List.count_cons_self,pow_succ]
      ring
    · rw [ite_eq_right hj,List.count_cons_of_ne hj,mul_left_comm]

theorem monomial_nonneg [Fintype I] (F : (I → ℝ) → ℝ) (hF : Continuous F)
    (h₀ : ∀ q, 0 ≤ F q) (l : List (Bool × I)) :
    0 ≤ ∫ z, F (profile z) * monomial z l ∂product I := by
  classical
  by_cases he : ∀ k, Even (l.count k)
  · refine integral_nonneg fun z => mul_nonneg (h₀ _) ?_
    rw [monomial,Finset.prod_list_map_count]
    exact Finset.prod_nonneg fun k _ => (he k).pow_nonneg _
  obtain ⟨k,hk⟩ := not_forall.mp he
  obtain ⟨T,hT,hq,hc⟩ := reflection k
  let P (z : I → Circle) := F (profile z) * monomial z l
  have hP : Continuous P := (hF.comp continuous_profile).mul (continuous_monomial l)
  have hp : (∫ z, P (T z) ∂product I) = ∫ z, P z ∂product I := by
    rw [← integral_map hT.aemeasurable hP.aestronglyMeasurable,hT.map_eq]
  have hn (z) : P (T z) = -P z := by
    unfold P
    rw [hq,monomial_reflect k (hc z),(Nat.not_even_iff_odd.mp hk).neg_one_pow]
    ring
  simp only [hn,integral_neg] at hp
  change 0 ≤ ∫ z, P z ∂product I
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Positive
end
