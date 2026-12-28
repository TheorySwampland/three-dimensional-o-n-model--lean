module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Peel

/-! Interchange two independent sums of full arm pairs and then
stop either pair, keeping both continuation words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut

open NonGaussian Bridge Bridge.Chain
open Amplitude (before rest traced)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {D H : I → Prop} {b d : I × I}

omit [Fintype I] [DecidableEq I] in
theorem before_nested (h : ∀ i, D i → H i) (u : List I) :
    before H u = before D u ++ before H (rest D u) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    by_cases hi : D i
    · unfold before rest at *
      simp [hi,h i hi,ih]
    simp [before,rest,hi]

theorem table_exchange (a b c d : I × I) (p q : I → ℝ)
    (F : List I → List I → Cost I) :
    table g a b p (fun u v => table g c d q (F u v)) =
      table g c d q (fun w z => table g a b p (fun u v => F u v w z)) := by
  let J (u w : List I × List I) := F u.1 u.2 w.1 w.2 *
    (bare g c.1 d.1 w.1 * bare g c.2 d.2 w.2 * move g (w.1++w.2) 1 q) *
    (bare g a.1 b.1 u.1 * bare g a.2 b.2 u.2 * move g (u.1++u.2) 1 p)
  refine Eq.trans ?_ ((tsum_comm (f := J)).trans ?_)
  · simp only [table,← ENNReal.tsum_mul_right,tsum_prod',J]
  simp only [table,← ENNReal.tsum_mul_right,tsum_prod',J]
  exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ =>
    mul_right_comm ..

theorem peel_second (a c : I × I) (hd : Out D d) (p q : I → ℝ)
    (K : List I → List I → List I → Cost I) :
    table g a b p (fun u v => table g c d q (fun w z =>
      K (before D w ++ before D z) u v (rest D w) (rest D z))) =
      traced g D c q (fun y j _ s =>
        table g a b p (fun u v => table g y d s (K j u v))) := by
  rw [table_exchange g a b c d p q (fun u v w z =>
    K (before D w ++ before D z) u v (rest D w) (rest D z)),
    peel g c hd q (fun j w z => table g a b p (fun u v => K j u v w z))]
  congr 1
  funext y j _ s
  exact (table_exchange g a b y d p s (K j)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut
