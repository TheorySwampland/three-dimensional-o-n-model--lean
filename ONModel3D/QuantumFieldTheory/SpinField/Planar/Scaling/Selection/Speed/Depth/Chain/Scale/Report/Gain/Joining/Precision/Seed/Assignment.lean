module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Neutral

/-! Split the actual assignment into selected and unselected
letters, without adding any free summation variables. -/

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

open Finset
open Acceleration.Start (Source)

variable {A V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def splitEquiv (A : Type) (hy : Y ⊆ X) :
    (↥X → A) ≃ ((↥Y → A) × (↥(X \ Y) → A)) where
  toFun c := (fun i => c ⟨i.val,hy i.property⟩,fun i => c ⟨i.val,(mem_sdiff.mp i.property).1⟩)
  invFun c i := if h : i.val ∈ Y then c.1 ⟨i.val,h⟩
    else c.2 ⟨i.val,mem_sdiff.mpr ⟨i.property,h⟩⟩
  left_inv c := by
    funext i
    dsimp only
    split <;> rfl
  right_inv c := by
    apply Prod.ext
    · funext i
      exact dite_eq_left i.property
    · funext i
      exact dite_eq_right (mem_sdiff.mp i.property).2

variable (S : Source F u r θ V) (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U : Site → A → Space F (r/2) r {0})

def rest (Z : Finset Site) := (Finset.equivFinOfCardEq (rfl : Z.card = Z.card)).symm

def mixed (hy : Y ⊆ X) (h : Y.card = l) (d : (↥Y → A) × (↥(X \ Y) → A)) :
    V [×l]→L[ℝ] Space F u r X :=
  (Append.extend θ S.pos S.lower hy (background S U (rest (X \ Y)) d.2)).compContinuousMultilinearMap
    ((choice S J d.1).chosen Y l h)

def assigned (hy : Y ⊆ X) (h : Y.card = l) (c : ↥X → A) :=
  mixed S J U hy h (splitEquiv A hy c)

theorem assigned_sum [Fintype A] (hy : Y ⊆ X) (h : Y.card = l) (v : Fin l → V)
    (hj : ∀ x v, ∑ a, J x a v = S.column x v)
    (hg : ∀ x, ∑ a, U x a = point θ (unit F (r/2) r {0})) :
    ∑ c : ↥X → A, assigned S J U hy h c v =
      includeCell F r le_rfl hy (S.chosen Y l h v) := by
  refine Eq.trans (Fintype.sum_equiv (splitEquiv A hy) _
    (fun d => mixed S J U hy h d v) fun _ => rfl) ?_
  rw [Fintype.sum_prod_type]
  change ∑ a : ↥Y → A, ∑ b : ↥(X \ Y) → A, Append.extend θ S.pos S.lower hy
    (background S U (rest (X \ Y)) b) ((choice S J a).chosen Y l h v) = _
  simp_rw [Append.extend_sum,background_sum _ _ _ hg,Append.extend_unit]
  rw [← map_sum,choice_sum S J h v hj,← tight_chosen S h v,include_trans]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
