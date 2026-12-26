module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Algebra
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge.Definition

/-! The real-field test for a common transverse source. The field may be signed, and the test weights are nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable {d : V → ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
  {G : V × Fin N → V × Fin N → ℝ}

variable {f g : (V → SpinSpace N) → ℝ} {w : V → ℝ} {b : Fin N}


def readout (b : Fin N) (w : V → ℝ) (y : V → SpinSpace N) := ∑ i, w i * y i b

def marked (J : V → V → ℝ) (h : V → SpinSpace N) (w : V → ℝ)
    (f : (V → SpinSpace N) → ℝ) :=
  ∑ i, w i * ∑ j, w j * through J h f i j 1

def defect (J : V → V → ℝ) (h : V → SpinSpace N) (b : Fin N) (w : V → ℝ)
    (f : (V → SpinSpace N) → ℝ) :=
  mass J h (fun y => f y * readout b w y ^ 2) 1 - marked J h w f

def first (J : V → V → ℝ) (h : V → SpinSpace N) (b : Fin N) (w : V → ℝ)
    (f : (V → SpinSpace N) → ℝ) :=
  mass J h (fun y => f y * readout b w y) 1

omit [DecidableEq V] in
theorem continuous_readout (b : Fin N) (w : V → ℝ) : Continuous (readout b w) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (Pair.smooth i b).continuous

omit [DecidableEq V] in
theorem first_lens (b : Fin N) (w : V → ℝ) : Lens (first J h b w) :=
  mass_lens.weight (continuous_readout b w)

theorem defect_lens (hJ : ∀ x y, 0 ≤ J x y) (b : Fin N) (w : V → ℝ) :
    Lens (defect J h b w) :=
  (mass_lens.weight ((continuous_readout b w).pow 2)).difference
    (Lens.combine w fun i => Lens.combine w fun j => through_lens hJ i j)

theorem bridge_lens (hJ : ∀ x y, 0 ≤ J x y) (b : Fin N) (w : V → ℝ) (i j : V) :
    Lens (fun f => Bridge.M J h f b w i j) :=
  Lens.combine w fun k => Lens.combine w fun l =>
    ((through_lens hJ i k).weight (Pair.smooth l b).continuous).weight (Pair.smooth j b).continuous

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
