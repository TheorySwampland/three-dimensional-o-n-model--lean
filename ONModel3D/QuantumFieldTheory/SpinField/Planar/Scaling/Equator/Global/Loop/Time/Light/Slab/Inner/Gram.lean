module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Reflect

/-! # A Gram trace as an observable and its reflection on a periodic path -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner

open Matrix
open Chess (openPath)

/-- The two factors of the Gram matrix supply the two unmarked steps
at the joins of the path and its reflected copy. -/
theorem gram_trace {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (K : Matrix I I ℂ) (hK : K.IsHermitian) (hne : ∀ i j, K i j ≠ 0)
    (G : Matrix J I ℂ) (hG : Gᴴ*G = K) (h : ℕ) (f : (Fin (h+1) → I) → ℂ) :
    let A := G * openPath K h f * Gᴴ
    (A*Aᴴ).trace = ∑ x : ZMod (2*(h+1)) → I,
      (∏ i, K (x i) (x (i+1))) *
        (f (fun j => x j.val) * star (f (fun j => x (-1-j.val)))) := by
  let W := openPath K h f
  let A := G*W*Gᴴ
  change (A*Aᴴ).trace = _
  have hA : Aᴴ = G*Wᴴ*Gᴴ := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have htrace : (A*Aᴴ).trace = (W*K*Wᴴ*K).trace := by
    calc
      _ = (G*(W*K*Wᴴ)*Gᴴ).trace := by
        rw [hA, ← hG]
        simp only [A, Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.trace_mul_cycle, hG, Matrix.trace_mul_comm K (W*K*Wᴴ)]
  have hone : openPath K 1 (fun _ => 1) = K := by
    rw [Chess.openPath_blank K 1 hne, pow_one]
  have hforward : W*K = openPath K (h+1) (fun z => f (fun j => z ⟨j.val, by omega⟩)) := by
    calc
      _ = W * openPath K 1 (fun _ => 1) := by rw [hone]
      _ = _ := by
        change openPath K h f * openPath K 1 (fun _ => 1) = _
        rw [Chess.openPath_mul]
        simp only [mul_one]
  have hback : Wᴴ*K =
      openPath K (h+1) (fun z => star (f (fun j => z ⟨j.rev.val, by omega⟩))) := by
    calc
      _ = Wᴴ * openPath K 1 (fun _ => 1) := by rw [hone]
      _ = _ := by
        change (openPath K h f)ᴴ * openPath K 1 (fun _ => 1) = _
        rw [Chess.openPath_adjoint K hK, Chess.openPath_mul]
        simp only [mul_one]
        rfl
  let F (z : Fin (2*(h+1)+1) → I) :=
    f (fun j => z ⟨j.val, by omega⟩) * star (f (fun j => z ⟨h+1+j.rev.val, by omega⟩))
  have hmat : W*K*Wᴴ*K = openPath K (2*(h+1)) F := by
    rw [← Chess.openPath_cast K (two_mul (h+1)).symm F]
    calc
      _ = (W*K)*(Wᴴ*K) := by rw [mul_assoc (W*K)]
      _ = _ := by
        rw [hforward, hback, Chess.openPath_mul]
        rfl
  rw [htrace, hmat, Chess.trace_openPath]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  have hidx (j : Fin (h+1)) :
      (↑(h+1+j.rev.val) : ZMod (2*(h+1))) = -1-(j.val : ZMod (2*(h+1))) := by
    have hl : h+1+j.rev.val+j.val+1 = 2*(h+1) := by
      rw [Fin.val_rev]
      omega
    have hz : (↑(h+1+j.rev.val+j.val+1) : ZMod (2*(h+1))) = 0 := by
      rw [hl, ZMod.natCast_self]
    apply eq_sub_iff_add_eq.mpr
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [Nat.cast_add, Nat.cast_one] using hz
  simp only [F, hidx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner
end
