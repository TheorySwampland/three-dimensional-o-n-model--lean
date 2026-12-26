module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Trace
import Mathlib.Tactic

/-! Projecting the noise onto the moving radial direction gives three
terms, including the central angular score. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream
open Leaf (Side)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} (G : Graph N V E) (q : Base N V E)
    {s : ℝ} {x : Space E} {i : Side E}

theorem noise_coord (hp : 0 < G.T q s x true i) (l : Fin 2) :
    x (axis i l) = G.T q s x true i * part (unit G q s x i) l - part 1 l -
      s * part (G.drift q (i,true)) l := by
  rw [unit, part_div, mul_div_cancel₀ _ hp.ne', part_Z]
  unfold axis
  ring

theorem noise_dot (hp : 0 < G.T q s x true i) :
    x (axis i 0) * part (unit G q s x i) 0 + x (axis i 1) * part (unit G q s x i) 1 =
      G.T q s x true i - (unit G q s x i).re - s * speed G q s x i := by
  rw [noise_coord G q hp, noise_coord G q hp]
  have he := congrArg (G.T q s x true i * ·) (square_parts G q hp)
  simp [part, speed] at he ⊢
  linarith only [he]

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem radial (t : E → ℝ) (hs : 0 < s) (hT : Leaf.Pos (G.T q s x true)) :
    let T := G.T q s x true
    Ito.radial (backward G t q) s x =
      ∑ i, (T i / s - (unit G q s x i).re / s - speed G q s x i) *
        velocity G t q s i T := by
  intro T
  rw [Ito.radial, sum_index]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ∀ l, backward G t q s x (axis i l) =
      part (unit G q s x i) l * velocity G t q s i T := fun _ => rfl
  have hz : ∀ l, backward G t q s x ((i,false),l) = 0 := fun _ => rfl
  rw [he, he, hz, hz, mul_zero, mul_zero, add_zero, add_zero]
  have hp := congrArg (fun z => z * velocity G t q s i T) (noise_dot G q (hT i))
  unfold T at hp ⊢
  field_simp
  linarith only [hp]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
