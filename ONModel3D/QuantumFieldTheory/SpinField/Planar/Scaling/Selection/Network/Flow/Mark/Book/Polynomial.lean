module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Template

/-! At the real base point the printed front and rear become the two polynomial tables. A single complementary insertion is precisely the polynomial cut at that sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Critical.Interaction (Kernel)
open Mobius.Table (Kit zoom act mark cut coef)
open scoped Classical

variable {κ : Type} [Fintype κ] {b : Book κ} {F : Frame κ} {Δ : ℝ} {k : Kit κ}
    {L : Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)} {K : Kernel 2}
    (he : F.ends = b.ends) (hf : F.Prints Δ k)

include he hf

theorem encode_front (j : κ) :
    encode Δ (b.front ℝ Frame.unit j) = k.inner j := by
  rw [front_eq,map_sum,← hf.inner,he]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,encode_pattern]; rfl

theorem encode_rear (j : κ) :
    encode Δ (b.rear ℝ Frame.unit j) = act Δ (Mobius.sphere 0 1 one_pos) (k.outer j) := by
  rw [rear_eq,map_sum,← hf.outer,he]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,encode_pattern]; rfl

theorem encode_erase (hd : ∀ i j, k.entry i j = entry D i j)
    (h : Agrees L K Δ) (hs : Similar L) (q : Sphere) (y : Space ℝ)
    (hy : ∀ j, b.rear ℝ q j * y ∈ inside ℝ) :
    encode Δ (b.erase L D q y) = mark K Δ k q.1 q.2.val (encode Δ y) := by
  have hp (j : κ) : L (b.rear ℝ q j * y) =
      Mobius.Table.value K (act Δ (Mobius.sphere 0 1 one_pos) (k.outer j) *
        encode Δ (affine ℝ (undo q) y)) := by
    rw [h.pull hs q (hy j),map_mul,← b.affine_rear,undo_affine,map_mul,encode_rear he hf]
  have hu : zoom Δ q.1 q.2.val (encode Δ (affine ℝ (undo q) y)) = encode Δ y := by
    rw [← encode_affine,affine_undo]
  have hq : zoom Δ (-(q.2.val⁻¹ • q.1)) q.2.val⁻¹ (encode Δ y) =
      encode Δ (affine ℝ (undo q) y) := (encode_affine Δ (undo q) y).symm
  have hi (i : κ) : encode Δ (b.front ℝ q i) = zoom Δ q.1 q.2.val (k.inner i) := by
    rw [← b.affine_front ℝ q i,encode_affine,encode_front he hf]
  rw [mark,hq,cut,map_sub,map_sum,hu,erase,map_sub,map_sum]
  refine congrArg (encode Δ y - ·) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [map_smul,hi,coef,hd,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
