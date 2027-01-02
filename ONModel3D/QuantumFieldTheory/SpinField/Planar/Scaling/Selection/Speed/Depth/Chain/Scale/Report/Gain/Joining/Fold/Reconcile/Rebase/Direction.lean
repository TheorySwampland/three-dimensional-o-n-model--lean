module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Past

/-! Align two visits on their entire signed overlap. The steps at a common physical time are the same measured maps with invertible first coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase

open Network Filter Finset WordJet Meet Actual
open Meet.Resolvent (Sequence)
open Lag.Align (Through)
open Lag.Ordinary (argument)
open Actual.Window (direction direction_zero)
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {N : ℕ → ℕ} {T : ℕ → FormalMultilinearSeries ℝ X X} {i j s k : ℕ}

def visit (s j : ℕ) := move (-(j:ℤ)) s

def chart (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))) (s j : ℕ) :=
  direction R (fun _ => -(j:ℤ)) s

theorem visit_add (s i j : ℕ) : visit (visit s i) j = visit s (i+j) := by
  unfold visit move
  omega

structure Signed (T : ℕ → FormalMultilinearSeries ℝ X X)
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))
    (N : ℕ → ℕ) (s k : ℕ) : Prop where
  center : Through k (direction R (fun _ => 0) s) (FormalMultilinearSeries.id ℝ X 0)
  step : ∀ z : ℤ, z.natAbs ≤ N s → (z+1).natAbs ≤ N s →
    (T (move z s)).comp (direction R (fun _ => z) s) = direction R (fun _ => z+1) s
  unit : ∀ z : ℤ, z.natAbs ≤ N s → IsUnit (Meet.Posterior.first (T (move z s)))

theorem same_time (s : ℕ) (z : ℤ) (j : ℕ) :
    move (-(j:ℤ)) (move z s) = move (z-j) s := by
  unfold move
  omega

variable [FiniteDimensional ℝ X] {z : ℤ}

private theorem descend (h : Signed T R N s k) (h' : Signed T R N (move z s) k)
    (hR : ∀ s, R s 0 = 0) (hz : z.natAbs ≤ N s) (hz' : z ≠ 0) (a : ℕ)
    (hi : (z-a).natAbs ≤ N s) (ha : a ≤ N (move z s)) :
    Through k ((chart R (move z s) a).comp (argument R s z))
      (direction R (fun _ => z-a) s) := by
  rw [argument,ite_eq_right hz']
  induction a with
  | zero =>
    have he := h'.center.comp (Through.refl k (direction R (fun _ => z) s))
    rw [Through.id (direction_zero hR _ _)] at he
    simpa only [chart,Nat.cast_zero,neg_zero,sub_zero] using he
  | succ a ih =>
    have he := h'.step (-((a+1:ℕ):ℤ)) (by omega) (by omega)
    rw [same_time,show -((a+1:ℕ):ℤ)+1 = -(a:ℤ) by omega] at he
    have hf := h.step (z-((a+1:ℕ):ℤ)) hi (by omega)
    rw [show z-((a+1:ℕ):ℤ)+1 = z-(a:ℤ) by omega] at hf
    have h₀ : ((chart R (move z s) (a+1)).comp (direction R (fun _ => z) s)) 0 = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      rw [FormalMultilinearSeries.comp_coeff_zero',chart,direction_zero hR,
        _root_.zero_apply,_root_.zero_apply]
    apply Lag.Align.cancel _ (h.unit _ hi) h₀ (direction_zero hR _ _)
    rw [← FormalMultilinearSeries.comp_assoc,chart,he,hf]
    exact ih (by omega) (by omega)

theorem Signed.align (h : Signed T R N s k) (h' : Signed T R N (move z s) k)
    (hR : ∀ s, R s 0 = 0) (hz : z.natAbs ≤ N s)
    {j' : ℕ} (hj : j ≤ N s) (hj' : j' ≤ N (move z s)) (he : (j':ℤ) = j+z) :
    Through k ((chart R (move z s) j').comp (argument R s z)) (chart R s j) := by
  by_cases h₀ : z = 0
  · subst z
    rw [argument,ite_eq_left rfl,FormalMultilinearSeries.comp_id,
      show move 0 s = s by unfold move; omega,show j' = j by omega]
    exact Through.refl k (chart R s j)
  have hm := descend h h' hR hz h₀ j' (by omega) hj'
  rw [show z-j' = -(j:ℤ) by omega] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase
end
