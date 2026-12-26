module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge.Factor

/-! Separate the two directions in each numbered edge copy. Their
currents are the sum and difference of the original two net flows, and
the color difference is a sum of products of direction signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge

open PhaseDiagram Finset
open XY.Current.Label
open Arrow (net delta)

variable {V E : Type} {n : E → ℕ}

/-- An orientation of the fixed undirected multigraph. -/
abbrev Orientation (n : E → ℕ) := ∀ e, Fin (n e) → Bool

def combine (n : E → ℕ) : Orientation n × Orientation n ≃ Sheet n where
  toFun d e j := (d.1 e j, d.2 e j)
  invFun w := (fun e j => (w e j).1, fun e j => (w e j).2)
  left_inv _ := rfl
  right_inv _ := rfl

def flux (x : Orientation n) (e : E) : ℤ := ∑ j, sign (x e j)

theorem flux_first (x y : Orientation n) :
    flux x = net (decode (combine n (x,y))).val.1 + net (decode (combine n (x,y))).val.2 :=
  funext fun e => sum_A (combine n (x,y) e)

theorem flux_second (x y : Orientation n) :
    flux y = net (decode (combine n (x,y))).val.1 - net (decode (combine n (x,y))).val.2 :=
  funext fun e => sum_D (combine n (x,y) e)

theorem delta_combine (x y : Orientation n) (e : E) :
    delta (decode (combine n (x,y))).val e =
      ∑ j, (sign (x e j) : ℝ) * sign (y e j) := by
  have he : (∑ j, sign (x e j) * sign (y e j)) =
      ((Arrow.total (decode (combine n (x,y))).val.1 e : ℤ) -
        Arrow.total (decode (combine n (x,y))).val.2 e) :=
    sum_reading (combine n (x,y) e)
  unfold delta
  exact_mod_cast he.symm

variable [Fintype E]

/-- Weight of an orientation at half of the original bias. -/
def half (u v : E → V) (t : E → ℝ) (x : Orientation n) :=
  tilt u v (fun e => t e / 2) (flux x)

theorem half_mul (u v : E → V) (t : E → ℝ) (x y : Orientation n) :
    half u v t x * half u v t y =
      tilt u v t (net (decode (combine n (x,y))).val.1) *
        tilt u v 0 (net (decode (combine n (x,y))).val.2) := by
  rw [half, half, flux_first x y, flux_second x y, tilt_half]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge
end
