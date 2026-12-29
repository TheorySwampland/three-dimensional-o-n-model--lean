module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two cross pairings form cycles in opposite orders. A direct
pairing instead gives the square of the mass of the pointwise product
kernel and may require a separate bound on its rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle

variable {I : Type*} [Fintype I] {w : I → ℝ} {G H : I → I → ℝ} {A B D : ℝ}

theorem pair (hw : ∀ i, 0 ≤ w i) (hw' : (∑ i, w i) ≤ 1)
    (hg : Row w G A) (hh : Row w H B) :
    (∑ a, ∑ b, ∑ c, ∑ d, w a*w b*w c*w d*G a b*G c d*
      (H a c*H b d + H a d*H b c)) ≤ 2*A^2*B^2 := by
  have hu := mixed_bound hw hw' hg hh hg hh
  have h (a b : I) :
      (∑ c, ∑ d, w a*w b*w c*w d*G a b*G c d*(H a c*H b d)) =
        ∑ c, ∑ d, w a*w b*w c*w d*G a b*H b c*G c d*H d a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    rw [(hg.entry d c).2,(hh.entry a d).2]
    ac_rfl
  have h' (a b c d : I) :
      w a*w b*w c*w d*G a b*G c d*(H a d*H b c) =
        w a*w b*w c*w d*G a b*H b c*G c d*H d a := by
    rw [(hh.entry a d).2]
    ac_rfl
  simp only [mul_add,Finset.sum_add_distrib,h,h']
  exact (add_le_add hu hu).trans_eq (by ring)

private theorem direct (hw : ∀ i, 0 ≤ w i) (hw' : (∑ i, w i) ≤ 1)
    (hk : Row w (fun a b => G a b*H a b) D) :
    (∑ a, ∑ b, ∑ c, ∑ d, w a*w b*w c*w d*G a b*G c d*(H a b*H c d)) ≤ D^2 := by
  have hd := pair_bound hw hw' hk
  have hn : 0 ≤ ∑ a, ∑ b, w a*w b*(G a b*H a b) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hw a) (hw b)) (hk.entry a b).1
  refine le_trans ?_ (pow_le_pow_left₀ hn hd 2)
  rw [sq]
  simp only [Finset.sum_mul,Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl)

theorem triple (hw : ∀ i, 0 ≤ w i) (hw' : (∑ i, w i) ≤ 1)
    (hg : Row w G A) (hh : Row w H B) (hk : Row w (fun a b => G a b*H a b) D) :
    (∑ a, ∑ b, ∑ c, ∑ d, w a*w b*w c*w d*G a b*G c d*
      (H a b*H c d + H a c*H b d + H a d*H b c)) ≤ D^2 + 2*A^2*B^2 := by
  simp only [add_assoc (H _ _ * H _ _),mul_add _ (H _ _*H _ _) (_+_),Finset.sum_add_distrib]
  exact add_le_add (direct hw hw' hk) (pair hw hw' hg hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle
end
