module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Definition

/-! A cut against an added mark either consumes the mark itself or
leaves it in place. Coincident old occurrences are kept separately. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

theorem cutP_shift (g : Graph I E) (v : I → ℝ) (i j : I)
    (F : Table I) (p n s t : I → ℕ) :
    cutP g v j F (p + Pi.single i 1) n (s + Pi.single i 1) t =
      cutP g v j (fun p' n' s' t' => F (p' + Pi.single i 1) n' (s' + Pi.single i 1) t')
        p n s t + response g 1 i j * F p n (s + Pi.single i 1) t := by
  have he : response g 1 i j * F p n (s + Pi.single i 1) t =
      ∑ k, response g 1 k j * (if i = k then F p n (s + Pi.single i 1) t else 0) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [cutP, cutP, he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hr := Chain.release_add k i (fun m => F m n (s + Pi.single i 1) t) p
  simp only [Chain.release] at hr
  rw [hr, ← mul_add, add_right_comm s, add_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
