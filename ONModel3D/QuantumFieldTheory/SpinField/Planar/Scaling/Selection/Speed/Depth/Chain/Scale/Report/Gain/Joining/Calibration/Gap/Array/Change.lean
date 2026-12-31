module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Insert

/-! Replace one child letter vector by a centered source. The padded
row is centered at the same child even on words outside its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array

open Finset Function
open scoped Classical

variable {I A E : Type} [DecidableEq I] [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset I) (b : A) (P : ContinuousMultilinearMap ℝ (fun _ : ↥S => E) ℝ)
    (U : A → E) (V : A → E)

def change (i : I) (w : I → A) : ℝ :=
  if h : i ∈ S then extend S b (row P (update (fun _ => U) ⟨i,h⟩ V)) w else 0

theorem centered (h : ∑ a, V a = 0) (i : I) (w : I → A) :
    ∑ a, change S b P U V i (update w i a) = 0 := by
  by_cases hi : i ∈ S
  · simp only [change,dite_eq_left hi]
    let j : ↥S := ⟨i,hi⟩
    refine extend_zero S b _ j ?_ w
    intro v
    let X := fun x : ↥S => U (v x)
    have he (a : A) :
        row P (update (fun _ => U) j V) (update v j a) =
          P.toContinuousLinearMap X j (V a) := by
      change P _ = P (update X j (V a))
      refine congrArg P (funext fun k => ?_)
      by_cases hk : k = j <;> simp [hk,X]
    refine Eq.trans (sum_congr rfl (fun a _ => he a)) ?_
    rw [← map_sum,h,map_zero]
  simp only [change,dite_eq_right hi,sum_const_zero]

variable [Fintype I]

theorem observe {J : Type} [Fintype J] [DecidableEq J] {f : J → ↥S} {L : (J → E) → ℝ} {e : E}
    (h : Insert P e f L) (hf : Function.Injective f)
    (hu : ∑ a, U a = e) (j : J) (a : J → A → ℝ) :
    ∑ w, change S b P U V (f j).val w * ∏ k, a k (w (f k).val) =
      L (update (fun k => mix U (a k)) j (mix V (a j))) := by
  simp only [change,dite_eq_left (f j).property]
  rw [sum_extend]
  have he (w : ↥S → A) (k : J) : pad S b w (f k).val = w (f k) := dite_eq_left (f k).property
  simp_rw [he]
  let Y := update (fun _ => U) (f j) V
  have hz (i : ↥S) (hi : i ∉ Set.range f) : ∑ x, Y i x = e := by
    rw [show Y i = U from update_of_ne (show i ≠ f j from fun h => hi ⟨j,h.symm⟩) _ _]
    exact hu
  have hex : (fun k => mix (Y (f k)) (a k)) =
      update (fun k => mix U (a k)) j (mix V (a j)) := by
    funext k
    unfold Y
    by_cases hk : k = j
    · subst k; rw [update_self,update_self]
    rw [update_of_ne hk,update_of_ne (hf.ne hk)]
  have hr := h.read hf hz a
  rw [hex] at hr
  convert hr using 2
  ext
  simp

theorem coupled {J K : Type} [Fintype J] [Fintype K] {f : J → ↥S} {g : K → ↥S}
    {L : (J ⊕ K → E) → ℝ} {e : E}
    (h : Insert P e (Sum.elim f g) L)
    (hf : Function.Injective f) (hg : Function.Injective g) (hd : ∀ j k, f j ≠ g k)
    (hu : ∑ a, U a = e) (a : J → A → ℝ) (c : K → A → ℝ) :
    ∑ w, extend S b (row P (fun _ => U)) w *
      ((∏ j, a j (w (f j).val)) * ∏ k, c k (w (g k).val)) =
      L (Sum.elim (fun j => mix U (a j)) (fun k => mix U (c k))) := by
  rw [sum_extend]
  have he (w : ↥S → A) (i : ↥S) : pad S b w i.val = w i := dite_eq_left i.property
  simp_rw [he]
  refine Eq.trans ?_ (pair (U := fun _ => U) h hf hg hd (fun _ => hu) a c)
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array
end
