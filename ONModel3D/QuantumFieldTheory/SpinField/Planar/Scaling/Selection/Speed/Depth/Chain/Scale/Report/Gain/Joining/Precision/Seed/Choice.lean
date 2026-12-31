module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Tight

/-! The labelled replacement columns sum to the prescribed
unmarked column before or after the selected-site assembly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (includeCell)
open Network.Flow.Slot (price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Acceleration.Start (Source layout)

variable {V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype A]
    (S : Source F u r θ V) (J : Site → A → V →L[ℝ] Space F (r/2) r {0})

def choice (c : ↥Y → A) : Source F (r/2) r θ V :=
  {tight S with column := fun x => if h : x ∈ Y then J x (c ⟨x,h⟩) else S.column x}

omit [Fintype A] in
theorem choice_on (c : ↥Y → A) (x : ↥Y) : (choice S J c).column x.val = J x.val (c x) := by
  simp only [choice,dite_eq_left x.property]

omit [Fintype A] in
theorem choice_bound (c : ↥Y → A) (hS : ∀ x, ‖S.column x‖ ≤ B)
    (hJ : ∀ x a, ‖J x a‖ ≤ B) (h : Y.card = l) :
    ‖(choice S J c).chosen Y l h‖ ≤ Real.exp θ.val * B^l := by
  apply Source.chosen_bound
  intro x
  simp only [choice]
  split
  · exact hJ x _
  · exact hS x

def orderEquiv (A : Type) (e : Fin l ≃ ↥Y) : (↥Y → A) ≃ (Fin l → A) :=
  Equiv.arrowCongr e.symm (Equiv.refl A)

theorem choice_product (e : Fin l ≃ ↥Y) (v : Fin l → V)
    (hs : ∀ x v, ∑ a, J x a v = S.column x v) :
    ∑ c : ↥Y → A, (choice S J c).product e v = (tight S).product e v := by
  let M := (layout F S.pos le_rfl e).product θ S.protect S.small
  let d := fun (i : Fin l) (a : A) => J (e i).val a (v i)
  have he : (fun i => ∑ a, d i a) = fun i => S.column (e i).val (v i) :=
    funext fun _ => hs _ _
  change _ = M (fun i => S.column (e i).val (v i))
  rw [← he,M.map_sum d]
  refine Fintype.sum_equiv (orderEquiv A e) _ _ fun c => ?_
  change M (fun i => (choice S J c).column (e i).val (v i)) = _
  simp only [choice_on]
  rfl

theorem choice_one (e : Fin 1 ≃ ↥Y) (v : V)
    (hs : ∀ x v, ∑ a, J x a v = S.column x v) :
    ∑ c : ↥Y → A, (choice S J c).place (e 0).val v = (tight S).place (e 0).val v := by
  let g := (orderEquiv A e).trans (Equiv.funUnique _ _)
  have he : ∑ c : ↥Y → A, (choice S J c).column (e 0).val v = S.column (e 0).val v := by
    refine Eq.trans ?_ (hs _ _)
    exact Fintype.sum_equiv g _ _ fun c => by rw [choice_on]; rfl
  let L := (includeCell F r (le_refl (r/2)) (Finset.Subset.refl {(e 0).val})).comp
    (Acceleration.Start.move F (r/2) r (e 0).val)
  change ∑ c : ↥Y → A, L ((choice S J c).column (e 0).val v) = L (S.column (e 0).val v)
  rw [← map_sum,he]

theorem choice_sum (h : Y.card = l) (v : Fin l → V)
    (hs : ∀ x v, ∑ a, J x a v = S.column x v) :
    ∑ c : ↥Y → A, (choice S J c).chosen Y l h v = (tight S).chosen Y l h v := by
  cases l with
  | zero => exact choice_product S J (Finset.equivFinOfCardEq h).symm v hs
  | succ k =>
    cases k with
    | zero =>
      let e := (Finset.equivFinOfCardEq h).symm
      let L := includeCell F r (le_refl (r/2)) (Finset.singleton_subset_iff.mpr (e 0).property)
      change (∑ c : ↥Y → A, L ((choice S J c).place (e 0).val (v 0))) =
        L ((tight S).place (e 0).val (v 0))
      rw [← map_sum,choice_one _ _ _ _ hs]
    | succ k => exact choice_product S J (Acceleration.Register.sorted Y _ h) v hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
