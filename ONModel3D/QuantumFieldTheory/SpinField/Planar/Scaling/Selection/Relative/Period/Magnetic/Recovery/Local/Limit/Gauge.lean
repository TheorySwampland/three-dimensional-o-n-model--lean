module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Convolution


/-! The sum of the norms of the forward images is a Lyapunov
function for a linear map whose powers are summable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit

open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E →L[ℝ] E} {T : ℕ → E →L[ℝ] E} {x e : ℕ → E} {b d : E}


def size (G : E →L[ℝ] E) (x : E) : ℝ := ∑' j : ℕ, ‖(G^j) x‖

def cost (G : E →L[ℝ] E) : ℝ := (∑' j : ℕ, ‖G^j‖) + 1

theorem cost_positive (G : E →L[ℝ] E) : 0 < cost G :=
  add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => norm_nonneg _) one_pos

theorem size_nonneg (G : E →L[ℝ] E) (x : E) : 0 ≤ size G x :=
  tsum_nonneg fun _ => norm_nonneg _

variable (h : Summable fun j : ℕ => ‖G^j‖)
include h

theorem images (x : E) : Summable fun j : ℕ => ‖(G^j) x‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (G^j).le_opNorm x) (h.mul_right _)

theorem size_bound (x : E) : size G x ≤ cost G * ‖x‖ := by
  refine le_trans ((images h x).tsum_le_tsum (fun j => (G^j).le_opNorm x) (h.mul_right _)) ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem contraction (x : E) : ‖x‖ + size G (G x) = size G x := by
  unfold size
  conv_rhs => rw [(images h x).tsum_eq_zero_add]
  simp only [pow_zero,one_apply_eq_self,pow_succ,mul_apply_eq_comp]

theorem norm_le_size (x : E) : ‖x‖ ≤ size G x :=
  (le_add_of_nonneg_right (size_nonneg G (G x))).trans_eq (contraction h x)

theorem size_add (x y : E) : size G (x+y) ≤ size G x + size G y := by
  unfold size
  rw [← (images h x).tsum_add (images h y)]
  exact (images h _).tsum_le_tsum (fun j => by rw [map_add]; exact norm_add_le _ _)
    ((images h x).add (images h y))

theorem decrement (x y : E) :
    size G (G x + y) ≤ size G x - ‖x‖ + cost G * ‖y‖ := by
  refine (size_add h _ _).trans (add_le_add ?_ (size_bound h _))
  exact le_sub_iff_add_le'.mpr (contraction h x).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit
end
