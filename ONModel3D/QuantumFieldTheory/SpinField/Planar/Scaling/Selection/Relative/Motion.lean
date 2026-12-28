module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Force

/-! The derivative columns of the pattern law carry the one-step
Jacobian. Both sides use the original block channel. Reading a finite
stationary quotient does not require the change of coordinates to
have a convergent power series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference Module MvPowerSeries
open UniqueCFT.Rigidity.Arc (QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read origin residue)

variable {A ι E : Type} [Fintype A] {c : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Channel c A} {b : Basis ι ℝ E} {D : Detector A E}
    {p : Pattern A → MvPowerSeries ι ℝ} {F : ι → MvPowerSeries ι ℝ}

def Carries (K : Channel c A) (p : Pattern A → MvPowerSeries ι ℝ)
    (F : ι → MvPowerSeries ι ℝ) : Prop :=
  ∀ x, update K _ p x = subst (step F) (p x)

def tangent (p : Pattern A → MvPowerSeries ι ℝ) (F : ι → MvPowerSeries ι ℝ)
    (M : ℕ) (j : ι) : Pattern A → QuotientRing ι F M :=
  read F M ∘ variation p j

variable [Fintype ι]

theorem Carries.fixed (h : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0) (M : ℕ) :
    update K _ (read F M ∘ p) = read F M ∘ p := by
  rw [← update_map]
  funext x
  rw [Function.comp_apply,h,read_step hz,Function.comp_apply]

theorem Carries.transport (h : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    (M : ℕ) (j : ι) :
    update K _ (tangent p F M j) - tangent p F M j =
      ∑ i, read F M (pderiv j (F i)) • tangent p F M i := by
  rw [tangent,← update_map,← update_variation]
  funext x
  simp only [Pi.sub_apply,Function.comp_apply,variation,Finset.sum_apply,
    tangent,Pi.smul_apply,smul_eq_mul]
  rw [h x]
  exact read_derivative hz M j (p x)

theorem Carries.project (h : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    (M : ℕ) {W : Type*} [AddCommGroup W] [Module (QuotientRing ι F M) W]
    (J : (Pattern A → QuotientRing ι F M) →ₗ[QuotientRing ι F M] W)
    (U : Module.End (QuotientRing ι F M) W)
    (hm : ∀ j, J (update K _ (tangent p F M j)) = U (J (tangent p F M j))) (j : ι) :
    U (J (tangent p F M j)) - J (tangent p F M j) =
      ∑ i, read F M (pderiv j (F i)) • J (tangent p F M i) := by
  rw [← hm,← map_sub,h.transport hz,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

/-- In detector coordinates the formal time step is forced by the
finite stochastic update, even if the detector is not injective on laws. -/
theorem Carries.force_eq (h : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    (t : ι → ℝ) (hx : ∀ i, column b D _ p i = C (t i) + X i) :
    force K b D p = F := by
  have hs := hasSubst_of_constantCoeff_zero (step_zero hz)
  let T : MvPowerSeries ι ℝ →ₐ[ℝ] MvPowerSeries ι ℝ := substAlgHom hs
  have he : update K _ p = T ∘ p :=
    funext fun x => (h x).trans (substAlgHom_apply hs _).symm
  funext i
  have hc : T (C (t i)) = C (t i) := T.commutes _
  rw [force,Pi.sub_apply,he,← column_map,Function.comp_apply,hx,map_add,hc,
    show T (X i) = step F i from substAlgHom_X hs i,step,← add_assoc,add_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
