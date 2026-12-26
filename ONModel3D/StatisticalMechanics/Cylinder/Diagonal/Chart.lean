module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Segment
public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Heat
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Diagonal
import Mathlib.Tactic

/-! Cut the physical torus by t+x or t−x. The first transverse coordinate stores the original time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

def sign {A : Type*} [Neg A] (rev : Bool) (v : A) : A := if rev then -v else v

def chart (rev : Bool) (b : ZMod L.val) : Fin L.val × Square L ≃ Site L where
  toFun p := (p.2 0, sign rev (b + ZMod.finEquiv L.val p.1 - p.2 0), p.2 1)
  invFun s := ((ZMod.finEquiv L.val).symm (level rev s - b), offset s 0)
  left_inv := by
    rintro ⟨j, z⟩
    refine Prod.ext ?_ ?_
    · change (ZMod.finEquiv L.val).symm _ = j
      rw [RingEquiv.symm_apply_eq]
      cases rev <;> simp [level, sign]
    funext i
    fin_cases i <;> simp [offset]
  right_inv := by
    rintro ⟨t, u, v⟩
    cases rev <;> simp [level, offset, sign]

def cyclic (n : ℕ) [NeZero n] (j : ℕ) : Fin n := (ZMod.finEquiv n).symm (j : ZMod n)

theorem cyclic_val {n : ℕ} [NeZero n] (j : Fin n) : cyclic n j.val = j := by
  rw [cyclic, ← FixedCenter.Large.Fold.val_finEquiv n j, ZMod.natCast_zmod_val,
    RingEquiv.symm_apply_apply]

theorem chart_at (rev : Bool) (b : ZMod L.val) (j : ℕ) (s : Site L)
    (hs : level rev s = b + (j : ZMod L.val)) :
    chart rev b (cyclic L.val j, offset s 0) = s := by
  apply (chart rev b).symm.injective
  rw [Equiv.symm_apply_apply]
  change (_, _) = ((ZMod.finEquiv L.val).symm (level rev s - b), _)
  rw [hs, add_sub_cancel_left]
  rfl

theorem chart_time (rev : Bool) (b : ZMod L.val) (j : Fin L.val) (z : Square L) :
    chart rev b (j,z) + (1, 0, 0) = chart rev b (j+1, z + delta L 1) := by
  simp [chart, delta]
  abel

theorem chart_side (rev : Bool) (b : ZMod L.val) (j : Fin L.val) (z : Square L) :
    chart rev b (j,z) + (0, sign rev 1, 0) = chart rev b (j+1, z) := by
  cases rev <;> simp [chart, sign] <;> abel

theorem chart_last (rev : Bool) (b : ZMod L.val) (j : Fin L.val) (z : Square L) :
    chart rev b (j,z) + (0, 0, 1) = chart rev b (j, z + Pi.single 1 1) := by
  simp [chart]

def rows (rev : Bool) (b : ZMod L.val) (σ : Site L → P) (j : Fin L.val) : Row P L :=
  fun z => σ (chart rev b (j,z))

def rowsEquiv (P : Type) {L : ℕ+} (rev : Bool) (b : ZMod L.val) :
    (Site L → P) ≃ (Fin L.val → Row P L) :=
  ((chart rev b).symm.arrowCongr (Equiv.refl P)).trans (Equiv.curry _ _ _)

theorem rowsEquiv_apply (rev : Bool) (b : ZMod L.val) (σ : Site L → P) :
    rowsEquiv P rev b σ = rows rev b σ := rfl

theorem rows_weight (rev : Bool) (b : ZMod L.val) (w : P → ℝ) (σ : Site L → P) :
    (∏ u, (w (σ u))^2) = ∏ j, weight w (rows rev b σ j)^2 := by
  rw [← (chart rev b).prod_comp, Fintype.prod_prod_type]
  simp only [weight_square]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
