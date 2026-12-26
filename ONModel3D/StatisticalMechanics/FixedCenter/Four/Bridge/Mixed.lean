module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge.Model
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Comparison

/-! A free pair is carried by a pinned path. After removing it
only the sign symmetry of the penalized coordinate is needed for positivity
of the remaining pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge

open Finset
open Wick (mass through)

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {a b d : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {f : (V → SpinSpace N) → ℝ} {s w : V → ℝ}

namespace Model

variable (A : Model J h f b d s)
include A

theorem marked_nonneg (i k u v : V) (r : V → ℝ) :
    0 ≤ through J h (fun y => f y * y u d * y v d) i k r := by
  have he : (fun y => f y * y u d * y v d) = fun y => y u d * y v d * f y :=
    funext fun _ => by ring
  rw [he]
  exact through_nonneg A.ferro
    (RealPair.pair_nonneg A.symm A.ferro A.zero A.smooth.continuous A.nonneg A.blind u v)
    i k r

theorem mixed_eq (i k u v : V) (r : V → ℝ) :
    mass J h (fun y => f y * y i b * y k b * y u d * y v d) r =
      through J h (fun y => f y * y u d * y v d) i k r := by
  have he : (fun y => f y * y i b * y k b * y u d * y v d) =
      fun y => f y * y u d * y v d * y i b * y k b := funext fun _ => by ring
  rw [he]
  exact Pair.two A.symm ((A.smooth.mul (Pair.smooth u d)).mul (Pair.smooth v d))
    ((A.flat.mul (Pair.flat_axis A.distinct u)).mul (Pair.flat_axis A.distinct v))
    A.free i k r

theorem mixed_nonneg (i k u v : V) (r : V → ℝ) :
    0 ≤ mass J h (fun y => f y * y i b * y k b * y u d * y v d) r := by
  rw [A.mixed_eq]
  exact A.marked_nonneg _ _ _ _ _

theorem mixed_through_nonneg (i j k l u v : V) (r : V → ℝ) :
    0 ≤ through J h (fun y => f y * y k b * y l b * y u d * y v d) i j r :=
  through_nonneg A.ferro (A.mixed_nonneg k l u v) i j r

theorem triple_derivative (i k j : V) :
    Pair.Derivative d (fun y => f y * y i b * y k b * y j d)
      (fun l y => Pair.delta l j * (f y * y i b * y k b) +
        -s l * (f y * y i b * y k b * y l d * y j d)) := by
  have h1 := A.slope.mul (Pair.flat_axis A.distinct.symm i)
  have h2 := h1.mul (Pair.flat_axis A.distinct.symm k)
  have h3 := h2.mul (Pair.derive_axis j d)
  intro l y
  refine (h3 l y).congr_deriv ?_
  unfold Pair.delta
  ring

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge
end
