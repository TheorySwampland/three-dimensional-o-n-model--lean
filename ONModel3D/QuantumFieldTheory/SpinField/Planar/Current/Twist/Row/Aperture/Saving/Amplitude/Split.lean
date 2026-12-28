module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Linear

/-! The screen partitions the independent contribution exactly. The
middle test looks at two successive clocks and can be shared by
the two inner integrations without freezing either earlier path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Bridge Bridge.Chain MeasureTheory
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {p q r s : I → ℝ} {F G : Reading I} {u v : List I}
variable {D H : I → Prop} {T : Test I} {x y : I} {U V : I × I}

theorem traced_add (D : I → Prop) (a : I × I) (p : I → ℝ)
    {f h k : I × I → List I → (I → ℝ) → Reading I}
    (hm : ∀ z i, Measurable fun t : (I → ℝ) × (I → ℝ) => h z i t.1 t.2)
    (he : ∀ z i r s, f z i r s = h z i r s + k z i r s) :
    traced g D a p f = traced g D a p h + traced g D a p k := by
  have h₁ (e : Flight I) : Measurable fun r =>
      step g D a.2 r fun d => h (e.2,d.2) (e.1++d.1) r :=
    measurable_step' g D a.2 (fun r d => h (e.2,d.2) (e.1++d.1) r)
      (fun d => hm _ _) measurable_id
  unfold traced
  rw [← step_add g D a.1 p h₁]
  congr 1
  funext e r
  rw [← step_add g D a.2 r (F := fun d => h (e.2,d.2) (e.1++d.1) r)
    (fun d => (hm _ _).comp measurable_prodMk_left)]
  exact congrArg (step g D a.2 r) (funext fun d => funext fun s => he _ _ _ _)

private theorem middle_add
    (ht : MeasurableSet {z : (I → ℝ) × (I → ℝ) × (I → ℝ) | T z.1 z.2.1 z.2.2})
    (z w U V : I × I) (i j : List I) (p q : I → ℝ) :
    middle g H (fun _ _ _ => True) z w U V i j p q =
      middle g H T z w U V i j p q +
      middle g H (fun p r s => ¬ T p r s) z w U V i j p q := by
  unfold middle
  apply traced_add
  · intro a k
    exact (measurable_payment g ht w U V i j (f := fun _ : Unit => p)
      (d := fun _ => q) measurable_const measurable_const a k).comp
        ((measurable_const (a := ())).prodMk measurable_id)
  intro a k r s
  by_cases h : T p r s <;> simp [payment,h]

private theorem second_add
    (ht : MeasurableSet {z : (I → ℝ) × (I → ℝ) × (I → ℝ) | T z.1 z.2.1 z.2.2})
    (z U V : I × I) (i : List I) (p : I → ℝ) :
    second g D H (fun _ _ _ => True) y z U V i p =
      second g D H T y z U V i p +
      second g D H (fun p r s => ¬ T p r s) y z U V i p := by
  unfold second
  apply traced_add
  · intro w j
    exact measurable_middle g ht H z w U V i j measurable_const measurable_snd
  exact fun w j _ q => middle_add g ht z w U V i j p q

theorem clear_add
    (ht : MeasurableSet {z : (I → ℝ) × (I → ℝ) × (I → ℝ) | T z.1 z.2.1 z.2.2}) :
    clear g D H (fun _ _ _ => True) x y U V =
      clear g D H T x y U V + clear g D H (fun p r s => ¬ T p r s) x y U V := by
  unfold clear
  apply traced_add
  · intro z i
    exact (measurable_second g ht D H y z U V i).comp measurable_snd
  exact fun z i _ p => second_add g ht z U V i p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
end
