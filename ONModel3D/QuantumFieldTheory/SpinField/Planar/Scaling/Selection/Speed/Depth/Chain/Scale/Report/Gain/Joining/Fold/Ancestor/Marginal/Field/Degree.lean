module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Field.Order

/-! Separate the linear response of the current degree from the nonlinear contributions of strictly earlier degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field

open Finset Reference
open Meet.Reading (Hilbert Sample positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Update (Layers)
open Update.Power (Form extract extract_sum weight)
open scoped Classical

variable {E V : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]

theorem linear_last {P : E → V} (h : Form 1 P) (n : ℕ) (v : ℕ → E) :
    extract ((n+1)^2) (n+1) (fun t => P (∑ i : Fin (n+1), t^(i.val+1) • v i.val)) =
      P (v n) := by
  obtain ⟨L,hL⟩ := h (fun i : Fin (n+1) => v i.val)
  let r := fun w : Fin 1 → Fin (n+1) => (w 0).val+1
  have hr (w) : r w ≤ (n+1)^2 := (show r w ≤ n+1 from (w 0).isLt).trans
    (Nat.le_mul_of_pos_left (n+1) (Nat.succ_pos n) |>.trans_eq (sq (n+1)).symm)
  have he (t : ℝ) :
      P (∑ i : Fin (n+1), t^(i.val+1) • v i.val) =
        ∑ w, t^r w • L w := by rw [hL]; simp [r]
  let a := fun i : Fin (n+1) => if i.val = n then (1:ℝ) else 0
  have hs : ∑ i : Fin (n+1), a i • v i.val = v n := by
    rw [Fin.sum_univ_castSucc]
    simp [a,show ∀ i : Fin n, i.val ≠ n from fun i => i.isLt.ne]
  have ht := hL a
  rw [hs] at ht
  simp_rw [he]
  rw [extract_sum hr,ht,sum_filter]
  simp [a,r,ite_smul]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {q : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)

def nonlinear (H : ℕ → Layers A) (n : ℕ) : Layers A :=
  ∑ d ∈ range n, extract ((n+1)^2) (n+1) (fun t s =>
    Update.potential hc hq s (d+1) (Node.flow H n t))

theorem surface (H : ℕ → Layers A) (n s : ℕ) :
    Node.surface hc hq H n s =
      Update.potential hc hq s 0 (H n) + nonlinear hc hq H n s := by
  rw [Node.surface,sum_range_succ',add_comm]
  unfold Node.flow
  rw [linear_last (Update.Power.potential_form hc hq s 0)]
  unfold nonlinear
  rw [Finset.sum_apply]
  refine congrArg (_ + ·) (sum_congr rfl fun d hd => ?_)
  have he := omit_last (Update.Power.potential_form hc hq s (d+1))
    (by omega) (Nat.succ_le_succ (mem_range.mp hd)) H
  simp only [extract,Finset.sum_apply,Pi.smul_apply]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field
end
