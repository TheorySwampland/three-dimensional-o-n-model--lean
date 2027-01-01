module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Indexed

/-! Insert one new row without changing any of the slots retained at other scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen

open Finset Network Network.Flow Acceleration
open Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ}
    {X Z : Finset Site} {D V T : Finset (Finset Site)}

open Fair (SlotIndex append Valid)
variable {j k : ℕ} {L : Finset SlotIndex}

def put (x : View F u r) (k : ℕ) (y : Row F u r) : View F u r :=
  fun i => if i.1 = k then y i.2 else x i

theorem put_self (x : View F u r) (k : ℕ) (y : Row F u r) (X : Finset Site) :
    put x k y (k,X) = y X := by simp only [put,ite_true]

theorem put_other (x : View F u r) (k : ℕ) (y : Row F u r)
    {i : SlotIndex} (h : i.1 ≠ k) : put x k y i = x i := by
  rw [put,ite_eq_right h]

theorem put_swap (x : View F u r) (y z : Row F u r) (h : j ≠ k) :
    put (put x j y) k z = put (put x k z) j y := by
  funext i
  by_cases hi : i.1 = k
  · have hj : i.1 ≠ j := fun e => h (e.symm.trans hi)
    simp only [put,ite_eq_left hi,ite_eq_right hj]
  simp only [put,ite_eq_right hi]

theorem put_update (x : View F u r) (k : ℕ) (y : Row F u r)
    (X : Finset Site) (M : Space F u r X) :
    put x k (update y X M) = update (put x k y) (k,X) M := by
  funext i
  obtain ⟨j,Y⟩ := i
  by_cases hj : j = k
  · subst j
    by_cases hy : Y = X
    · subst Y
      rw [put_self,Function.update_self,Function.update_self]
    have hn : (k,Y) ≠ (k,X) := fun h => hy (congrArg Prod.snd h)
    rw [put_self,Function.update_of_ne hy,Function.update_of_ne hn,put_self]
  have hn : (j,Y) ≠ (k,X) := fun h => hj (congrArg Prod.fst h)
  rw [Function.update_of_ne hn,put_other _ _ _ hj,put_other _ _ _ hj]

def Fresh (L : Finset SlotIndex) (k : ℕ) : Prop := ∀ i ∈ L, i.1 ≠ k

theorem Fresh.append (h : Fresh L k) (hj : j+1 ≠ k) : Fresh (Fair.append L j T) k := by
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact h i hi
  obtain ⟨X,_,rfl⟩ := mem_image.mp hi
  exact hj

theorem put_prod (x : View F u r) (y : Row F u r) (h : Fresh L (j+1)) :
    (∏ i ∈ append L j T, ‖put x (j+1) y i‖) =
      (∏ i ∈ L, ‖x i‖) * ∏ X ∈ T, ‖y X‖ := by
  have hd : Disjoint L (T.image (Prod.mk (j+1))) := by
    refine disjoint_left.mpr fun i hi he => ?_
    obtain ⟨X,_,rfl⟩ := mem_image.mp he
    exact h _ hi rfl
  have hi : Function.Injective (Prod.mk (j+1) : Finset Site → SlotIndex) :=
    fun _ _ he => congrArg Prod.snd he
  rw [append,prod_union hd,prod_image hi.injOn]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hl =>
      congrArg norm (put_other _ _ _ (h i hl)))
    (prod_congr rfl fun i _ => congrArg norm (put_self _ _ _ i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
