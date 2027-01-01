module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Arm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Select the positive branch using the real mixed pair at the origin. The larger radius bounds every higher coefficient of that same pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection

open Filter Finset Real TreeJet WordJet PowerSeries
open Wedge (Matches)
open WordJet.Refine (triangle)
open scoped Classical Topology

variable {A I J O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype O]
    {S : Finset Site} {U V : Set Site}
variable {Q : Model (↥S → A)} {Y : Kernel (↥S → A) I} {T : Kernel (↥S → A) J}
    {P : Kernel (↥S → A) O} {k : ℕ} {r s δ η M E B : ℝ}
    {F G H L : (↥S → A) → Direction}
    {u v : I → Direction} {b c : J → Direction} {z : Direction}

theorem shrink {γ : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hγ : 0 ≤ γ) (hu : γ ≤ 1) (he : s ≤ γ*r)
    (k : ℕ) (v : Direction) :
    testNorm k s (v-C (coeff 0 v)) ≤ γ * testNorm k r v := by
  rw [testNorm,radius_eq,testNorm,radius_eq,sum_range_succ',sum_range_succ',
    abs_of_nonneg hs,abs_of_nonneg hr]
  simp only [map_sub,coeff_C,Nat.succ_ne_zero,ite_false,ite_true,sub_self,map_zero,
    add_zero,sub_zero,pow_zero,mul_one]
  rw [mul_add,mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum fun n _ => ?_) (mul_nonneg hγ (apply_nonneg ..))
  rw [mul_left_comm γ]
  refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg ..)
  refine (pow_le_pow_left₀ hs he (n+1)).trans ?_
  rw [mul_pow,pow_succ γ]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hγ (pow_le_one₀ hγ hu)) (by positivity)

theorem branch (hB : 1 ≤ B) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (he : s*(64*B^2) ≤ r)
    (hm : testNorm k r z ≤ 4*B^2) (hz : |coeff 0 z-1| ≤ 1/16) :
    testNorm k s (1-z) ≤ 1/2 := by
  have hp : 0 < 64*B^2 := by have := zero_lt_one.trans_le hB; positivity
  have h₁ := shrink hs hr (inv_pos.mpr hp).le (inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hB)))
    ((le_inv_mul_iff₀ hp).mpr (by rw [mul_comm]; exact he)) k z
  have h₂ := (mul_le_mul_of_nonneg_left hm (inv_pos.mpr hp).le).trans
    (show (64*B^2)⁻¹*(4*B^2) ≤ 1/16 from (inv_mul_le_iff₀ hp).mpr (by linarith))
  have ht := h₁.trans h₂
  have hu : testNorm k s (C (coeff 0 z) - 1) ≤ 1/16 := by
    rw [← map_one (C (R := ℝ)),← map_sub,radius_C,realNorm_eq]
    exact hz
  rw [← neg_sub,map_neg_eq_map]
  exact (triangle ..).trans ((add_le_add ht hu).trans (by norm_num))

theorem Pair.small (h : Pair Q Y U k r s M B η E F G u v) (hs : 0 ≤ s) (hr : s ≤ r) :
    Wedge.area Q Y k s u v ≤ E :=
  (Wedge.both_mono (Q.charge_nonneg Y) (fun _ _ => Exchange.reduce hs hr k _)).trans h.area

theorem Pair.level (h : Pair Q Y U k r s M B η E F G u v)
    (a : Arm Q T V k r s M B η E H b)
    (hd : Disjoint U V) (he : 4*M*η ≤ E) (hE : 0 ≤ E) (hB : 1 ≤ B)
    (hs : 0 ≤ s) (hr : s ≤ r)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) {τ : ℝ} (ht : τ ≤ E)
    (hn : Q.Faithful (Y.join T) k s δ τ)
    (hx : testNorm k r (Q.law (G*H)-1) ≤ E/2)
    (hy : testNorm k r (Q.law (F*H)-z) ≤ E/2)
    (hz : testNorm k s (1-z) ≤ 1/2) :
    Level Q Y k s B E u v z := by
  have hu := h.parent.compare a hd he hs hr hx
  rw [← neg_sub,map_neg_eq_map] at hu
  exact Exchange.level hn hδ hδ' ht hE hB (h.fine.small hs hr) (h.parent.small hs hr)
    (a.small hs hr) (h.small hs hr) hu (h.fine.compare a hd he hs hr hy) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection
end
