module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Chart.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Test

/-! The value on a finite array of normal inputs is determined by the prices on point inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber point unit slot toSlot)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne)
open scoped Classical Topology

variable {κ A : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site} {θ : Wide} {M ℓ n : ℕ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

local notation "E" => Space F (r/2) r {0}

def Regular (f : (Fin n → Space F u r {0}) → ℝ) :=
  ∀ x i, Tested (fun M => f (update x i M))

theorem Regular.ext (θ : Wide) {f g : (Fin n → Space F u r {0}) → ℝ}
    (hf : Regular f) (hg : Regular g)
    (h : ∀ x : Fin n → Fiber F u r {0}, f (fun i => point θ (x i)) =
      g (fun i => point θ (x i))) : f = g := by
  have he (S : Finset (Fin n)) (x : Fin n → Space F u r {0}) (w : Fin n → Fiber F u r {0})
      (hw : ∀ i ∉ S, x i = point θ (w i)) : f x = g x := by
    induction S using Finset.induction_on generalizing x w with
    | empty =>
      rw [funext (fun i => hw i (notMem_empty i))]
      exact h w
    | @insert i S hi ih =>
      have hh : (fun M => f (update x i M)) = (fun M => g (update x i M)) := by
        refine Shield.Final.Frozen.point_ext θ (hf x i) (hg x i) fun z =>
          ih _ (update w i z) ?_
        intro j hj
        by_cases hji : j = i
        · subst j
          rw [update_self,update_self]
        rw [update_of_ne hji,update_of_ne hji]
        exact hw j (by simp [hji,hj])
      simpa only [Function.update_eq_self] using congrFun hh (x i)
  exact funext fun x => he univ x (fun _ => unit F u r {0})
    (fun i hi => (hi (mem_univ i)).elim)

theorem layout_regular (θ : Wide)
    (L : Support.Layout F (r/2) u r r (fun _ : Fin n => {0}) Y)
    (hA : 1 ≤ F.protect) (hs : r/2 < 1/2) (T : Table.Map (Fiber F u r Y)) :
    Regular (fun x => N.eval _ (L.product θ hA hs x) T) := by
  have ht : Tested ((N.eval _).flip T) := ⟨_,fun _ => rfl⟩
  exact fun x i => Turn.tested_slot L θ hA hs ht x i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion
end
