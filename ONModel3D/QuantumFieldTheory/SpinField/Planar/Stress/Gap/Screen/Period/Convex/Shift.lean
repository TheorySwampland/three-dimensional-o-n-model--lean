module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Definition

/-! # Translation invariance of the two-link current pairing -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge

variable {B H : Type} {L : ℕ} [NeZero L]

namespace Convex

theorem integral_equiv {I : Type} [Fintype I] (e : Equiv.Perm I) (F : (I → Circle) → ℝ) :
    (∫ σ, F (σ ∘ e) ∂XY.product I) = ∫ σ, F σ ∂XY.product I := by
  have hp := measurePreserving_piCongrLeft (fun _ : I => XY.uniform) e.symm
  refine Eq.trans ?_ (hp.integral_comp' F)
  refine integral_congr_ae (ae_of_all _ fun σ => congrArg F ?_)
  funext x
  change σ (e x) = _
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Circle)
    e.symm σ (e x)).symm

def translate (t : Time L) (B : Type) : Equiv.Perm (Vertex L B) :=
  Equiv.prodCongr (Equiv.addLeft t) (Equiv.refl B)

variable [Fintype B] [Fintype H]

theorem weight_shift (u v : H → B) (β : ℝ) (t : Time L) (σ : SpinTable L B) :
    weight L u v β (σ ∘ translate t B) = weight L u v β σ := by
  let e := Equiv.prodCongr (Equiv.addLeft t) (Equiv.refl (B ⊕ H))
  unfold weight Twist.graphWeight
  apply congrArg Real.exp
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  rintro ⟨i,z|h⟩ _
  · change β * XY.re (σ (t+i,z) / σ (t+(i+1),z)) =
      β * XY.re (σ (t+i,z) / σ (t+i+1,z))
    rw [add_assoc]
  rfl

omit [NeZero L] in
theorem V_shift (β : ℝ) (t s : Time L) (a : B → ℝ) (σ : SpinTable L B) :
    V β s a (σ ∘ translate t B) = V β (t+s) a σ := by
  apply Finset.sum_congr rfl
  intro z _
  have he (r : Time L) : current β r z (σ ∘ translate t B) = current β (t+r) z σ := by
    change -β * XY.im (σ (t+r,z) / σ (t+(r+1),z)) =
      -β * XY.im (σ (t+r,z) / σ (t+r+1,z))
    rw [add_assoc]
  rw [D,D,he,he,← add_sub_assoc]

theorem average_shift (u v : H → B) (β : ℝ) (t : Time L) (F : SpinTable L B → ℝ) :
    Twist.average (weight L u v β) (fun σ => F (σ ∘ translate t B)) =
      Twist.average (weight L u v β) F := by
  have hh := integral_equiv (translate t B) (fun σ => F σ * weight L u v β σ)
  simp only [weight_shift] at hh
  rw [Twist.average,Twist.average,hh]

end Convex

variable [Fintype B] [Fintype H]

theorem K_translate (u v : H → B) (β : ℝ) (t s : Time L) (a b : B → ℝ) :
    -Twist.average (weight L u v β) (fun σ => V β t a σ * V β s b σ) =
      K u v β (s-t) a b := by
  unfold K
  rw [← Convex.average_shift u v β t (fun σ => V β 0 a σ * V β (s-t) b σ)]
  simp only [Convex.V_shift,add_zero,add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
