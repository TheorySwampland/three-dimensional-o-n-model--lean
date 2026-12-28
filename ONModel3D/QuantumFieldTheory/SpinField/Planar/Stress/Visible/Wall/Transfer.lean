module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Determinant.Definition

/-! # Conjugation of the wall prediction operators -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist

variable {I : Type} [Fintype I] [DecidableEq I]
  {W U V F G : (I → Circle) → ℝ} {A B R S T : Finset I} {C : ℝ}

/-- Both deleted densities at the same observation. They are absolute
densities relative to product Haar measure. -/
def mass (W : (I → Circle) → ℝ) (T : Finset I) (U V : (I → Circle) → ℝ)
    (x : I → Circle) : ℝ := U x * V x / marginal T W x

/-- Transfer from S to T after dividing the incoming and outgoing
predictions by their respective deleted marginals. -/
def link (W : (I → Circle) → ℝ) (S T : Finset I) (U V : (I → Circle) → ℝ)
    (x y : I → Circle) : ℝ := two W S T x y / (U x * V y)

theorem good_mass (hw : Good W) (T : Finset I) (hu : Good U) (hv : Good V) :
    Good (mass W T U V) :=
  ⟨(hu.cont.mul hv.cont).div (hw.record T).cont (fun x => ((hw.record T).pos x).ne'),
    fun x => div_pos (mul_pos (hu.pos x) (hv.pos x)) ((hw.record T).pos x)⟩

theorem link_continuous (hw : Good W) (S T : Finset I) (hu : Good U) (hv : Good V) :
    Continuous (Function.uncurry (link W S T U V)) :=
  (two_continuous hw S T).div ((hu.cont.comp continuous_fst).mul (hv.cont.comp continuous_snd))
    (fun z => (mul_pos (hu.pos z.1) (hv.pos z.2)).ne')

theorem link_bound (hw : Good W) (hu : Good U) (hv : Good V)
    (h : ∀ x y, two W S T x y ≤ C * U x * V y) (x y : I → Circle) :
    |link W S T U V x y| ≤ C := by
  have hp := mul_pos (hu.pos x) (hv.pos y)
  rw [link,abs_of_pos (div_pos (two_pos hw S T x y) hp),div_le_iff₀ hp,← mul_assoc]
  exact h x y

theorem link_integral {V' : (I → Circle) → ℝ}
    (hw : Good W) (hu : Good U) (hv : Good V) (hd : Disjoint S T)
    (hf : Continuous F) (hF : DependsOn F (S : Set I)) (y : I → Circle) :
    (∫ x, (F x * marginal S W x / V x) * link W S T U V' x y * mass W S U V x ∂XY.product I) =
      endpoint W T V' F y := by
  rw [endpoint,← two_integral hw hd hf hF,← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hx := ((hw.record S).pos x).ne'
  have hu' := (hu.pos x).ne'
  have hv' := (hv.pos x).ne'
  dsimp only [link,mass]
  rw [← div_div]
  field_simp

theorem terminal_integral (hw : Good W) (hu : Good U) (hv : Good V)
    (hf : Continuous F) (hg : Continuous G) (hF : DependsOn F (S : Set I)) :
    (∫ x, (F x * marginal S W x / V x) * endpoint W S U G x * mass W S U V x ∂XY.product I) =
      Twist.average W (fun z => F z * G z) := by
  rw [average_local_mul hw hF hf hg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hx := ((hw.record S).pos x).ne'
  have hu' := (hu.pos x).ne'
  have hv' := (hv.pos x).ne'
  dsimp only [endpoint,mass]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
