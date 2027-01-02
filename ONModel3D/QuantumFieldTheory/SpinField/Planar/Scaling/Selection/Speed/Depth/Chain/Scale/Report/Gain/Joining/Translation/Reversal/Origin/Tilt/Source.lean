module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Display
import Mathlib.Tactic.Ring

/-! Changing the set of active letters does not change the underlying chart. Sum the interior labels first and insert actual vacuum slots everywhere else. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset hiding expect
open Network Network.Flow Acceleration
open Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Translation (Tilt)
open Precision.Chart (represents exposed)
open Support (Space)
open scoped Classical

variable {κ A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {m : ℕ} {F : Frame κ} {r τ : ℝ} {θ : Wide}
    {X V : Finset Site} {T : Tilt (Word A m)}

def visible (V X : Finset Site) : Finset (↥V) := univ.filter fun i => i.val ∈ X

def privateMean (L : Word A m → Law A) (g : Site → A → ℝ)
    (x : ↥V → Word A m) := ∏ i, (L (x i)).mean (g i.val)

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem private_bound (L : Word A m → Law A) {g : Site → A → ℝ}
    (hg : ∀ i c, |g i c| ≤ 1) (x : ↥V → Word A m) :
    |privateMean L g x| ≤ 1 := by
  rw [privateMean,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => (L (x i)).abs_mean_bound (hg i.val)

variable (O : ContinuousMultilinearMap ℝ (fun _ : ↥V => Space F (r/2) r {0}) ℝ)
    (q : ↥V → Word A m → Space F (r/2) r {0}) (L : Word A m → Law A)
    (G : Site → A → Space F (r/2) r {0})
    (hr : represents O L q (fun i => Precision.Chart.price T τ i.val) (fun i => G i.val))
    (hq : ∀ x : ↥V → Word A m, O (fun i => q i (x i)) = exposed T τ V x)
    (he : ∀ i : ↥V, ∑ w, q i w = blank F θ r)

def tile (G : Site → A → Space F (r/2) r {0}) (g : Site → A → ℝ) (i : Site) :=
  ∑ c, g i c • G i c

include hr he in
omit [Nonempty A] [MeasurableSingletonClass A] in
theorem tiled (g : Site → A → ℝ) (hg : ∀ z ∉ X, ∀ a, g z a = 1) :
    O (fun i => pad θ X (fun j => tile G g j.val) i.val) =
      O (fun i => ∑ w, ((if i.val ∈ X then Precision.Chart.price T τ i.val w else 1) *
          (L w).mean (g i.val)) • q i w) := by
  refine Precision.Chart.replace_all O _ _ fun y i => ?_
  by_cases hi : i.val ∈ X
  · simp only [pad,dite_eq_left hi,tile,map_sum,map_smul,smul_eq_mul,ite_eq_left hi]
    simp_rw [hr y i,Law.mean,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun c _ => ?_
    ring
  have hmean (w : Word A m) : (L w).mean (g i.val) = 1 := by
    rw [show g i.val = fun _ => 1 from funext (hg i.val hi),Law.mean_const]
  simp only [pad,dite_eq_right hi,ite_eq_right hi,hmean,one_mul,one_smul,he]

include hr he hq in
omit [Nonempty A] [MeasurableSingletonClass A] in
theorem source (g : Site → A → ℝ) (hg : ∀ z ∉ X, ∀ a, g z a = 1) :
    O (fun i => pad θ X (fun j => tile G g j.val) i.val) =
      read (factor T τ V) (fun x => exposed T τ V x * privateMean L g x) (visible V X) := by
  rw [tiled O q L G hr he g hg]
  rw [Precision.Chart.graph_sum (J := fun _ => Word A m) O q
    (fun i w => (if i.val ∈ X then Precision.Chart.price T τ i.val w else 1) *
      (L w).mean (g i.val))]
  refine sum_congr rfl fun x _ => ?_
  rw [hq,prod_mul_distrib,← prod_filter]
  unfold privateMean visible factor
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
