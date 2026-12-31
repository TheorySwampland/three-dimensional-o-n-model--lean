module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Choice

/-! The untouched source is a product of strong-price graphs.
Summing all its letters gives the normalized empty graph, even
when the set of sites is empty. -/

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

open Letter.Period.Magnetic.Placement (stack)
open Acceleration.Support (Layout)
open Acceleration.Start (Source layout layout_cost)

theorem stack_zero (w : Fin n → Flow.Family) (h : ∀ i, (w i).1 = 0) :
    (stack w).1 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (w 0).1 + (stack (fun i : Fin n => w i.succ)).1 = 0
    rw [h 0,ih _ (fun i => h i.succ)]

theorem assemble_unit {v s : ℝ} {P : Fin n → Finset Site}
    (L : Layout F u v r s P X) :
    L.assemble (fun i => unit F u r (P i)) = unit F v s X := by
  apply Subtype.ext
  have hh : ∀ w : Flow.Family, w.1 = 0 → w = Letter.Period.Magnetic.Placement.empty := by
    rintro ⟨n,w⟩ hn
    change n = 0 at hn
    subst n
    exact Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))
  exact hh _ (stack_zero (L.family (fun i => unit F u r (P i))) (fun _ => rfl))

variable {V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Source F u r θ V) (U : Site → A → Space F (r/2) r {0})

def background (e : Fin l ≃ ↥Z) (c : ↥Z → A) : Space F (r/2) r Z :=
  (layout F S.pos le_rfl e).product θ S.protect S.small
    (fun i => U (e i).val (c (e i)))

theorem background_sum [Fintype A] (e : Fin l ≃ ↥Z)
    (hs : ∀ x, ∑ a, U x a = point θ (unit F (r/2) r {0})) :
    ∑ c : ↥Z → A, background S U e c = point θ (unit F (r/2) r Z) := by
  let L := layout F S.pos le_rfl e
  let M := L.product θ S.protect S.small
  let d := fun (i : Fin l) => U (e i).val
  have he : (fun i => ∑ a, d i a) = fun _ => point θ (unit F (r/2) r {0}) :=
    funext fun _ => hs _
  have hg : ∑ c : ↥Z → A, background S U e c = M (fun i => ∑ a, d i a) := by
    rw [M.map_sum d]
    exact Fintype.sum_equiv (orderEquiv A e) _ _ fun _ => rfl
  rw [hg,he]
  exact (L.product_point θ S.protect S.small (fun _ => unit F (r/2) r {0})).trans
    (congrArg (point θ) (assemble_unit L))

theorem background_bound (e : Fin l ≃ ↥Z) (c : ↥Z → A)
    (hu : ∀ x a, ‖U x a‖ ≤ B) :
    ‖background S U e c‖ ≤ Real.exp θ.val * B^l := by
  refine ((layout F S.pos le_rfl e).product_bound θ S.protect S.small _).trans ?_
  rw [layout_cost]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => ‖U (e i).val (c (e i))‖)
      (fun i _ => norm_nonneg _) (fun i _ => hu _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
