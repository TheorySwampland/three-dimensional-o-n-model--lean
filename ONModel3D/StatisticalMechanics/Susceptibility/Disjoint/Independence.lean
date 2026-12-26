module

public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Definition

/-! Independence of the angular variables on disjoint regions. Multiplying
the angles of one region by a fresh uniform table leaves the integral
unchanged and separates that region from the others. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Disjoint

open MeasureTheory PhaseDiagram

variable {V I : Type} [Fintype V] [DecidableEq V]

/-- Dependence on the angles of the indicated region only. -/
def Local (S : Finset V) (F : (V → Circle) → ℂ) : Prop :=
  ∀ x y, (∀ z ∈ S, x z = y z) → F x = F y

theorem integral_split {S : Finset V} {F G : (V → Circle) → ℂ}
    (hF : Continuous F) (hG : Continuous G) (hS : Local S F)
    (hT : ∀ x y, (∀ z, z ∉ S → x z = y z) → G x = G y) :
    ∫ x, F x * G x ∂XY.product V =
      (∫ x, F x ∂XY.product V) * (∫ x, G x ∂XY.product V) := by
  have h (y : V → Circle) :
      ∫ x, F (y * x) * G x ∂XY.product V = ∫ x, F x * G x ∂XY.product V := by
    let r : V → Circle := fun z => if z ∈ S then y z else 1
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ := XY.product V) (fun x => F x * G x) r)
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact congrArg₂ (· * ·) (hS _ _ fun z hz => by simp [r, hz])
      (hT _ _ fun z hz => by simp [r, hz])
  have hc : Continuous (Function.uncurry fun y x => F (y * x) * G x) :=
    (hF.comp (continuous_fst.mul continuous_snd)).mul (hG.comp continuous_snd)
  have h' (x : V → Circle) :
      ∫ y, F (y * x) * G x ∂XY.product V = (∫ y, F y ∂XY.product V) * G x := by
    rw [integral_mul_const, integral_mul_right_eq_self]
  have he := integral_integral_swap_of_hasCompactSupport (μ := XY.product V)
    (ν := XY.product V) hc (.of_compactSpace _)
  simpa only [h, h', integral_const, probReal_univ, one_smul, integral_const_mul] using he

theorem integral_factor (S : I → Finset V) (F : I → (V → Circle) → ℂ)
    (hd : ∀ x y, x ≠ y → _root_.Disjoint (S x) (S y))
    (hc : ∀ x, Continuous (F x)) (hl : ∀ x, Local (S x) (F x)) (T : Finset I) :
    ∫ z, ∏ x ∈ T, F x z ∂XY.product V = ∏ x ∈ T, ∫ z, F x z ∂XY.product V := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    simp only [Finset.prod_insert hi]
    rw [← ih]
    refine integral_split (hc i) (continuous_finsetProd _ fun x _ => hc x) (hl i) ?_
    intro z w h
    refine Finset.prod_congr rfl fun x hx => hl x z w fun v hv => h v ?_
    exact Finset.disjoint_left.mp (hd x i (by rintro rfl; exact hi hx)) hv

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Disjoint
end
