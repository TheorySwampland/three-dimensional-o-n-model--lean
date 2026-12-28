module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Past

/-! Cut an ordered pair into three paths. A cut through two slots at the same visit has a one-site middle path. No nontrivial jump is required between the two marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Record.Contact (spendAt)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {x y : I}

omit [Fintype I] [DecidableEq I] in
private theorem last_injective (x : I) : Function.Injective (fun s : List I => s++[x]) :=
  fun _ _ h => List.append_cancel_right h

omit [Fintype I] [DecidableEq I] in
private theorem first_injective (x : I) : Function.Injective (fun s : List I => x::s) :=
  fun _ _ h => (List.cons.inj h).2

theorem ordered_cut (x y : I) (P : List I → Prop) (W : List I → ℝ≥0∞)
    (F : List I → List I → List I → ℝ≥0∞)
    (h : ∀ v u w : List I, (v++x::u).getLast? = some y → P (v++x::u).dropLast →
      W ((v++x::u)++w) ≤ F (v++[x]) (x::u) (y::w)) :
    (∑' w, (ordered x y P w : ℝ≥0∞) * W w) ≤ ∑' v, ∑' u, ∑' w, F v u w := by
  let K (w s : List I) := if s.getLast? = some y ∧ P s.dropLast then W (s++w) else 0
  have he (w : List I) : (∑' s : List I,
      ((if P s then (s++[y]).count x else 0 : ℕ) : ℝ≥0∞) * W (s++y::w)) ≤
      ∑' v, ∑' u, F (v++[x]) (x::u) (y::w) := by
    refine le_trans ?_ ((Signed.tsum_cut x (K w)).ge.trans ?_)
    · refine le_trans ?_ (tsum_comp_le_tsum_of_injective (last_injective y)
        (fun s => (s.count x : ℝ≥0∞) * K w s))
      refine tsum_le_tsum fun s => ?_
      by_cases hs : P s <;> simp [K,hs]
    refine tsum_le_tsum fun v => tsum_le_tsum fun u => ?_
    unfold K
    split
    · rename_i hr
      exact h v u w hr.1 hr.2
    exact zero_le
  rw [ordered,census_sum,tsum_comm]
  refine le_trans (tsum_le_tsum he) ?_
  rw [tsum_comm]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective (last_injective x)
    (fun v => ∑' u, ∑' w, F v u w))
  refine tsum_le_tsum fun v => ?_
  rw [tsum_comm]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective (first_injective x)
    (fun u => ∑' w, F (v++[x]) u w))
  exact tsum_le_tsum fun u => tsum_comp_le_tsum_of_injective (first_injective y)
    (F (v++[x]) (x::u))

variable (g : Bridge.Graph I E) (a b : I)

def joint (x y : I) (v u w : List I) :=
  bare g a x v * bare g x y u * bare g y b w * integrate (v++u++w) (Z g) 1 / Z g 1

omit [Fintype I] in
private theorem join_bare (x : I) (v w : List I) :
    bare g a b ((v++[x])++w) = bare g a x (v++[x]) * bare g x b (x::w) := by
  rw [List.append_assoc,List.singleton_append,Signed.bare_cut,
    ← Chain.Site.bare_reverse g x a (v++[x]),List.reverse_append,List.reverse_singleton,
    List.singleton_append]

private theorem extra (x y : I) (v u w : List I) :
    integrate ((v++[x])++u++y::w) (Z g) =
      integrate ([x,y]++((v++u)++w)) (Z g) := by
  rw [Signed.integrate_append,Signed.integrate_append,Signed.integrate_append]
  change integrate v (primitive x (integrate u (primitive y (integrate w (Z g))))) = _
  rw [integrate_primitive v x (measurable_integrate u
    (measurable_primitive _ (measurable_integrate w (measurable_Z g)))),
    ← Signed.integrate_append,integrate_primitive (v++u) y
      (measurable_integrate w (measurable_Z g)),← Signed.integrate_append]
  rfl

theorem atom_joint (v u w : List I) (h : (v++x::u).getLast? = some y) :
    atom g a b ((v++x::u)++w) [x,y] = joint g a b x y (v++[x]) (x::u) (y::w) := by
  obtain ⟨s,hs⟩ := List.getLast?_eq_some_iff.mp h
  have he : bare g a b ((v++x::u)++w) = bare g a y (v++x::u) * bare g y b (y::w) := by
    rw [hs,join_bare]
  have hf : bare g a y (v++x::u) = bare g a x (v++[x]) * bare g x y (x::u) := by
    simpa only [List.append_assoc,List.singleton_append] using join_bare g a y x v u
  rw [atom,joint,he,hf,extra]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
