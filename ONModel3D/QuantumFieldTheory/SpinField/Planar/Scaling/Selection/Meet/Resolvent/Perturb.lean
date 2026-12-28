module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent.Right
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Trichotomy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Right
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compare the fixed and moving equations in the same exponential
weight. Invert the moving equation once for all admissible discounts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent

open Green Real Filter Finset

section
variable {H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L R : H →L[ℝ] G} {P : H →L[ℝ] X} {γ ρ K δ : ℝ} {M : Mode L R P ρ K}
    {S : Finset ℤ} {U V : ℤ → H →L[ℝ] G}

/-- Read the perturbed equation on the fixed solution. -/
def test (M : Mode L R P ρ K) (S : Finset ℤ) (U V : ℤ → H →L[ℝ] G) :
    Data X G S →L[ℝ] Data X G S :=
  (P.comp (solve M S 0)).prod (ContinuousLinearMap.pi fun j : ↥S =>
    (V j.val).comp (solve M S (j.val+1)) - (U j.val).comp (solve M S j.val))

theorem test_value (M : Mode L R P ρ K) (S : Finset ℤ) (U V : ℤ → H →L[ℝ] G)
    (f : Data X G S) (i : ↥S) :
    (test M S U V f).2 i = V i.val (solve M S (i.val+1) f) - U i.val (solve M S i.val f) := rfl

theorem Right.identity (h : Right M) (f : Data X G S) :
    test M S (fun _ => L) (fun _ => R) f = f := Prod.ext (h.pin f) (funext (h.step f))

/-- The unknown in the inverse equation is the *undiscounted*
source. The conjugation is used only for the norm estimate. -/
def weighted (M : Mode L R P ρ K) (S : Finset ℤ) (U V : ℤ → H →L[ℝ] G) (γ : ℝ) :=
  (tilt X G S (-γ)).comp ((test M S U V).comp (tilt X G S γ))

theorem difference (M : Mode L R P ρ K) (S : Finset ℤ) (U V : ℤ → H →L[ℝ] G)
    (γ : ℝ) (f : Data X G S) (i : ↥S) :
    ((weighted M S (fun _ => L) (fun _ => R) γ - weighted M S U V γ) f).2 i =
      discount (-γ) i.val • ((equation L R i.val - equation (U i.val) (V i.val) i.val)
        (neighbors (fun j => solve M S j (tilt X G S γ f)) i.val)) := by
  conv_rhs => rw [_root_.sub_apply, smul_sub]
  rfl

def Close (S : Finset ℤ) (L R : H →L[ℝ] G) (U V : ℤ → H →L[ℝ] G) (δ : ℝ) : Prop :=
  ∀ i ∈ S, ‖R - V i‖ + ‖L - U i‖ ≤ δ

theorem Right.near (h : Right M) (hγ : 0 < γ) (hρ : γ < ρ) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) (he : Close S L R U V δ) :
    ‖1 - weighted M S U V γ‖ ≤ δ * cost γ ρ K ‖P‖ * exp γ := by
  have hc := cost_nonneg hγ hρ hK (norm_nonneg P)
  have ht : (1 : Data X G S →L[ℝ] Data X G S) = weighted M S (fun _ => L) (fun _ => R) γ := by
    apply ContinuousLinearMap.ext
    intro f
    change f = tilt X G S (-γ) (test M S (fun _ => L) (fun _ => R) (tilt X G S γ f))
    rw [h.identity, tilt_cancel]
  rw [ht]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [Prod.norm_def]
  apply max_le
  · change ‖P (solve M S 0 (tilt X G S γ f)) - P (solve M S 0 (tilt X G S γ f))‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [difference, norm_smul_of_nonneg (discount_pos _ _).le]
  have hm := neighbors_growth hγ.le
    (show 0 ≤ cost γ ρ K ‖P‖ * ‖f‖ by positivity)
    (z := fun j => solve M S j (tilt X G S γ f)) (bound hγ hρ hK M f) i.val
  have h₀ := (equation_difference L R (U i.val) (V i.val) i.val).trans (he i.val i.property)
  have h₁ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul h₀ hm (norm_nonneg _) hδ)
  refine (mul_le_mul_of_nonneg_left h₁ (discount_pos _ _).le).trans_eq ?_
  rw [discount, discount, neg_mul, Real.exp_neg]
  field_simp

end

variable {H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L R : H →L[ℝ] G} {P : H →L[ℝ] X} {γ ρ K δ : ℝ} {M : Mode L R P ρ K}
    {S : Finset ℤ} {U V : ℤ → H →L[ℝ] G}

theorem tilt_reverse (f : Data X G S) (γ : ℝ) :
    tilt X G S γ (tilt X G S (-γ) f) = f := by simpa only [neg_neg] using tilt_cancel f (-γ)

theorem factor_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (h : ‖1-T‖ ≤ 1/2) (x : E) : ‖x‖ ≤ 2 * ‖T x‖ := by
  have ht := (1-T).le_of_opNorm_le h x
  change ‖x - T x‖ ≤ _ at ht
  linarith only [ht,norm_sub_norm_le x (T x)]

/-- A bound obtained independently of the choice of right inverse.
The same ordinary correction can therefore be used at any discount
for which the perturbation is small. -/
theorem estimate (h : ‖1 - weighted M S U V γ‖ ≤ 1/2) (f : Data X G S) :
    ‖tilt X G S (-γ) f‖ ≤ 2 * ‖tilt X G S (-γ) (test M S U V f)‖ := by
  have hu := factor_two _ h (tilt X G S (-γ) f)
  simpa only [weighted,ContinuousLinearMap.comp_apply,tilt_reverse] using hu

variable [CompleteSpace X] [CompleteSpace G]

theorem correction (h : ‖1 - weighted M S U V γ‖ ≤ 1/2) :
    ∃ C : Data X G S →L[ℝ] Data X G S, ∀ f, test M S U V (C f) = f := by
  let W := weighted M S U V γ
  have hn : ‖1 - W.comp (ContinuousLinearMap.id ℝ (Data X G S))‖ ≤ 1/2 := by
    rw [ContinuousLinearMap.comp_id]
    exact h
  obtain ⟨Q,hQ,_⟩ := Reference.Boundary.correction W _ hn
  refine ⟨(tilt X G S γ).comp (Q.comp (tilt X G S (-γ))), fun f => ?_⟩
  have he := congrArg (tilt X G S γ) (hQ (tilt X G S (-γ) f))
  simpa only [W,weighted,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    tilt_reverse] using he

/-- Invert the moving equation once. All subsequent bounds use this
one linear choice, uniformly in the finite support. -/
theorem Right.correct (h : Right M) (hγ : 0 < γ) (hρ : γ < ρ) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) (he : Close S L R U V δ)
    (hsmall : δ * cost γ ρ K ‖P‖ * exp γ ≤ 1/2) :
    ∃ C : Data X G S →L[ℝ] Data X G S, (∀ f, test M S U V (C f) = f) ∧
      ∀ η > (0:ℝ), η < ρ → δ * cost η ρ K ‖P‖ * exp η ≤ 1/2 →
      ∀ f, ‖tilt X G S (-η) (C f)‖ ≤ 2 * ‖tilt X G S (-η) f‖ := by
  obtain ⟨C,hC⟩ := correction ((h.near hγ hρ hK hδ he).trans hsmall)
  refine ⟨C,hC,fun η hη hη' he' f => ?_⟩
  exact (estimate ((h.near hη hη' hK hδ he).trans he') (C f)).trans_eq (by rw [hC])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent
