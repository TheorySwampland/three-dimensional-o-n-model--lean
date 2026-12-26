module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Result

/-! Changing the radius of the scalar column relative to the pair of tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open Finset Ladder Endpoint
open Ladder.Insert (Scale)
open scoped Classical

variable {V : Type} [DecidableEq V] {K m J : ℕ} {site : Fin K → V} {u : ℝ}

/-- Keep the same shape and change only the radius. -/
def atRadius (Λ : Scale V) (hu : 0 < u) : Scale V :=
  {Λ with v := u, v_pos := hu}

/-- The change of radius acts diagonally on each order. -/
def factor (Λ : Scale V) (u : ℝ) (a : Cell J K V) := (Λ.v / u) ^ a.1.val

omit [DecidableEq V] in
theorem factor_le (Λ : Scale V) (hu : Λ.v ≤ u) (a : Cell J K V) :
    0 ≤ factor Λ u a ∧ factor Λ u a ≤ 1 := by
  have hv := Λ.v_pos
  have hu' := hv.trans_le hu
  exact ⟨pow_nonneg (by positivity) _,pow_le_one₀ (by positivity) ((div_le_one hu').mpr hu)⟩

omit [DecidableEq V] in
theorem radius_square (Λ : Scale V) (hu : 0 < u) {r : ℕ} (x : Fin r → V) :
    square Λ.A Λ.L Λ.T Λ.height u x =
      ((Λ.v/u)^r)^2 * square Λ.A Λ.L Λ.T Λ.height Λ.v x := by
  have hv := Λ.v_pos
  rw [square,square,← pow_mul,mul_comm r,div_pow]
  field_simp

theorem radius_coef (Λ : Scale V) (hu : 0 < u) (a : Cell J K V) :
    coef site m Λ.A Λ.L Λ.T Λ.height u a =
      factor Λ u a * coef site m Λ.A Λ.L Λ.T Λ.height Λ.v a := by
  have hv := Λ.v_pos
  have h : 0 ≤ factor Λ u a := pow_nonneg (by positivity) _
  have h₁ : 0 ≤ coef site m Λ.A Λ.L Λ.T Λ.height u a := Real.sqrt_nonneg _
  have h₂ : 0 ≤ coef site m Λ.A Λ.L Λ.T Λ.height Λ.v a := Real.sqrt_nonneg _
  refine (sq_eq_sq₀ h₁ (mul_nonneg h h₂)).mp ?_
  rw [coef_sq hu,mul_pow,coef_sq hv,radius_square Λ hu,mul_assoc]
  rfl

theorem radius_weight (Λ : Scale V) (hu : 0 < u) (I : Option (Set V)) (a : Cell J K V) :
    weight site m J (atRadius Λ hu) I a = factor Λ u a * weight site m J Λ I a := by
  simp only [weight,atRadius,labelWeight,radius_coef Λ hu]
  split_ifs
  · rfl
  · rw [mul_zero]

theorem weight_none (Λ : Scale V) :
    weight site m J Λ none = coef site m Λ.A Λ.L Λ.T Λ.height Λ.v := by
  funext a
  exact ite_eq_left (show Marked none a.2.1 from trivial)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
