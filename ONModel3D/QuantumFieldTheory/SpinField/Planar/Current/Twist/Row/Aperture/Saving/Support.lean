module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Definition

/-! The integrated clock decreases only at a previously occupied
vertex. Pointwise comparisons therefore need to hold just on the
attainable support of an exit and its remaining table. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} {D H : I → Prop} {q r s : I → ℝ} {x y : I}

def Kept (D : I → Prop) (q r : I → ℝ) : Prop :=
  0 ≤ r ∧ r ≤ q ∧ ∀ i, ¬ D i → r i = q i

def Out (D : I → Prop) (z : I × I) : Prop := ¬ D z.1 ∧ ¬ D z.2

theorem Kept.refl (D : I → Prop) (hq : 0 ≤ q) : Kept D q q :=
  ⟨hq,le_rfl,fun _ _ => rfl⟩

theorem Kept.trans (h : Kept D q r) (h' : Kept D r s) : Kept D q s :=
  ⟨h'.1,h'.2.1.trans h.2.1,fun i hi => (h'.2.2 i hi).trans (h.2.2 i hi)⟩

theorem Kept.mul (h : Kept D 1 q) (h' : Kept D 1 r) : Kept D 1 (q*r) := by
  refine ⟨fun i => mul_nonneg (h.1 i) (h'.1 i),fun i => ?_,fun i hi => ?_⟩
  · exact (mul_le_of_le_one_left (h'.1 i) (h.2.1 i)).trans (h'.2.1 i)
  simp only [Pi.mul_apply,h.2.2 i hi,h'.2.2 i hi,Pi.one_apply,mul_one]

variable [DecidableEq I]

theorem supported {F G : Reading I} {u : List I}
    (hq : 0 ≤ q) (hu : ∀ i ∈ u, D i) (h : ∀ r, Kept D q r → F r ≤ G r) :
    integrate u F q ≤ integrate u G q := by
  induction u generalizing q with
  | nil => exact h q (Kept.refl D hq)
  | cons a u ih =>
    simp only [integrate,primitive]
    obtain ⟨ha,hw⟩ := List.forall_mem_cons.mp hu
    refine setLIntegral_mono' measurableSet_Ioo fun t ht =>
      ih (Sector.update_nonneg hq a ht.1.le) hw fun r hr => h r (Kept.trans ?_ hr)
    exact ⟨Sector.update_nonneg hq a ht.1.le,Sector.update_le _ _ ht.2.le,
      fun i hi => Function.update_of_ne (show i ≠ a by rintro rfl; exact hi ha) _ _⟩

variable [Fintype I] [Fintype E] (g : Bridge.Graph I E)

theorem move_mono {u : List I} {F G : Reading I} (hq : 0 ≤ q) (hu : ∀ i ∈ u, D i)
    (h : ∀ r, Kept D q r → F r ≤ G r) :
    move g u F q ≤ move g u G q :=
  ENNReal.div_le_div_right (supported hq hu fun r hr => mul_le_mul_right (h r hr) _) _

theorem step_mono {F G : Flight I → Reading I} (hq : 0 ≤ q)
    (h : ∀ e, First D x e → ∀ r, Kept D q r → F e r ≤ G e r) :
    step g D x q F ≤ step g D x q G := by
  refine tsum_le_tsum fun e => ?_
  split
  · rename_i he
    exact mul_le_mul_right (move_mono g hq he.2.1 (h e he)) _
  exact le_rfl

theorem two_mono {a : I × I} {F G : I × I → (I → ℝ) → Reading I} (hq : 0 ≤ q)
    (h : ∀ z, Out D z → ∀ r, Kept D q r → ∀ s, Kept D r s → F z r s ≤ G z r s) :
    two g D a q F ≤ two g D a q G :=
  step_mono g hq fun e he r hr => step_mono g hr.1 fun f hf s hs =>
    h (e.2,f.2) ⟨he.2.2,hf.2.2⟩ r hr s hs

theorem inner_mono {F G : I × I → I × I → (I → ℝ) → Reading I}
    (h : ∀ z w, Out D z → Out D w → ∀ p, Kept D 1 p → ∀ q, Kept D 1 q →
      F z w p q ≤ G z w p q) :
    inner g D x y F ≤ inner g D x y G :=
  two_mono g zero_le_one fun z hz _ hp p hp' =>
    two_mono g zero_le_one fun w hw _ hq q hq' =>
      h z w hz hw p (hp.trans hp') q (hq.trans hq')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving
