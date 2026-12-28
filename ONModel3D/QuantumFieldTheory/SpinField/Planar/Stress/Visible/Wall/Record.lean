module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Average
public import Mathlib.Logic.Function.DependsOn

/-! # Continuous records of a finite angular Gibbs law -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist

variable {I : Type} [Fintype I] [DecidableEq I]
  {W U V F G : (I → Circle) → ℝ} {A B R S T : Finset I} {C : ℝ}

/-- A strictly positive continuous density before normalization. -/
structure Good {I : Type} (W : (I → Circle) → ℝ) : Prop where
  cont : Continuous W
  pos : ∀ x, 0 < W x

theorem Good.record (hw : Good W) (S : Finset I) : Good (marginal S W) :=
  ⟨continuous_marginal S hw.cont,marginal_pos S hw.cont hw.pos⟩

theorem Good.conditional (hw : Good W) (T : Finset I) (hf : Continuous F) :
    Continuous (Twist.conditional T W F) :=
  continuous_conditional T hw.cont hw.pos hf

theorem marginal_local (W : (I → Circle) → ℝ) (T : Finset I) :
    DependsOn (marginal T W) (T : Set I) :=
  fun _ _ he => congrArg (· / _) (pinned_congr T W he)

theorem conditional_local (W F : (I → Circle) → ℝ) (T : Finset I) :
    DependsOn (conditional T W F) (T : Set I) :=
  fun _ _ he => congrArg₂ (· / ·) (pinned_congr T _ he) (pinned_congr T _ he)

theorem read_integral (hw : Good W) (T : Finset I) (hf : Continuous F) :
    (∫ x, conditional T W F x * marginal T W x ∂XY.product I) = Twist.average W F := by
  have he (x : I → Circle) : conditional T W F x * marginal T W x =
      pinned T (fun z => F z * W z) x / ∫ z, W z ∂XY.product I := by
    rw [conditional,marginal,← mul_div_assoc,div_mul_cancel₀ _ (pinned_pos T hw.cont hw.pos x).ne']
  simp only [he,integral_div,integral_pinned_one T (hf.fun_mul hw.cont),Twist.average]

theorem conditional_mul_left (W : (I → Circle) → ℝ) (hF : DependsOn F (T : Set I))
    (G : (I → Circle) → ℝ) (x : I → Circle) :
    conditional T W (fun z => F z * G z) x = F x * conditional T W G x := by
  have he (z) : F (fixAngles T x z) = F x := hF (fun i hi => ite_eq_left hi)
  simp only [conditional,pinned,he,mul_assoc,integral_const_mul,mul_div_assoc]

theorem average_local_mul (hw : Good W) (hF : DependsOn F (T : Set I))
    (hf : Continuous F) (hg : Continuous G) :
    Twist.average W (fun z => F z * G z) =
      ∫ z, F z * conditional T W G z * marginal T W z ∂XY.product I := by
  rw [← read_integral hw T (hf.fun_mul hg)]
  simp only [conditional_mul_left W hF]

/-- Joint density with both wall arguments kept in the ambient angle space. -/
def two (W : (I → Circle) → ℝ) (S T : Finset I) (x y : I → Circle) : ℝ :=
  marginal (S∪T) W (fixAngles S x y)

theorem two_continuous (hw : Good W) (S T : Finset I) :
    Continuous (Function.uncurry (two W S T)) :=
  (hw.record (S∪T)).cont.comp (continuous_fixAngles S)

theorem two_pos (hw : Good W) (S T : Finset I) (x y : I → Circle) :
    0 < two W S T x y := (hw.record (S∪T)).pos _

theorem two_integral (hw : Good W) (hd : Disjoint S T)
    (hf : Continuous F) (hF : DependsOn F (S : Set I)) (y : I → Circle) :
    (∫ x, F x * two W S T x y ∂XY.product I) =
      conditional T W F y * marginal T W y := by
  have he (x : I → Circle) : two W S T x y = given S T W x y * marginal T W y := by
    rw [two,marginal,marginal,← mul_div_assoc,given_mul S T hw.cont hw.pos]
    rfl
  simp only [he,← mul_assoc,integral_mul_const,integral_given hd hw.cont hf (fun _ _ e => hF e)]

/-- A normalized endpoint after dividing by its deleted-edge marginal. -/
def endpoint (W : (I → Circle) → ℝ) (T : Finset I) (V F : (I → Circle) → ℝ)
    (x : I → Circle) : ℝ :=
  conditional T W F x * marginal T W x / V x

theorem endpoint_continuous (hw : Good W) (T : Finset I) (hv : Good V) (hf : Continuous F) :
    Continuous (endpoint W T V F) :=
  ((hw.conditional T hf).mul (hw.record T).cont).div hv.cont (fun z => (hv.pos z).ne')

/-- An upper bound by independent endpoint and wall densities controls
both signs of the observable. -/
theorem endpoint_le (hw : Good W) (hu : Good U) (hv : Good V)
    (hd : Disjoint S T) (hf : Continuous F) (hF : DependsOn F (S : Set I))
    (h : ∀ x y, two W S T x y ≤ C * marginal S U x * V y) (y : I → Circle) :
    |endpoint W T V F y| ≤ C * Twist.average U (fun z => |F z|) := by
  have hc : Continuous (fun x => two W S T x y) :=
    (two_continuous hw S T).comp (continuous_id.prodMk continuous_const)
  have hle := compare_integrals (m := XY.product I) hc (hu.record S).cont hf.abs
    (fun z => abs_nonneg _) (R := C * V y) (fun z => (h z y).trans_eq (by ring))
  rw [integral_marginal hu.cont hf.abs (fun _ _ e => congrArg abs (hF e))] at hle
  rw [endpoint,abs_div,abs_of_pos (hv.pos y),div_le_iff₀ (hv.pos y),
    ← two_integral hw hd hf hF]
  refine abs_integral_le_integral_abs.trans ?_
  simp only [abs_mul,abs_of_pos (two_pos hw S T _ y)]
  exact hle.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
