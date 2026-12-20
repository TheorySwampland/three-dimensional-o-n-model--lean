module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile.Stack

/-! Decompose the two periodic energies of continuity/tail.md.
All transverse bonds, including bonds between distinct blocks on
the same layer, are retained in the strictly positive layer weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Layer
open scoped ENNReal Topology InnerProductSpace

variable {N : ℕ+}

variable {k d Q : ℕ}

def coupling (a b : Spin N × Spin N) : ℝ :=
  ⟪a.1.val,b.1.val⟫_ℝ + ⟪a.2.val,b.2.val⟫_ℝ

def withinLayer (x : State N k) : ℝ :=
  ∑ u, (coupling (x u) (x (u.1+1,u.2)) + coupling (x u) (x (u.1,u.2+1)))

def across (x y : State N k) : ℝ := ∑ u, coupling (x u) (y u)

def layerWeight (β : ℝ) (x : State N k) : ℝ := Real.exp (β * withinLayer x)

theorem layerWeight_pos (β : ℝ) (x : State N k) : 0 < layerWeight β x := Real.exp_pos _

theorem continuous_layerWeight (N : ℕ+) (k : ℕ) (β : ℝ) :
    Continuous (layerWeight (N := N) (k := k) β) := by
  have hc (u v : Plane k) : Continuous fun x : State N k => coupling (x u) (x v) :=
    ((continuous_subtypeVal.comp (continuous_apply u).fst).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp (continuous_apply v).fst)).add
      ((continuous_subtypeVal.comp (continuous_apply u).snd).inner (𝕜 := ℝ)
        (continuous_subtypeVal.comp (continuous_apply v).snd))
  exact (continuous_const.mul (continuous_finsetSum _ fun u _ =>
    (hc u (u.1+1,u.2)).add (hc u (u.1,u.2+1)))).rexp

theorem across_eq (h : 2^(k+2) = d*Q) (β : ℝ) (x y : State N k) :
    Real.exp (β * across x y) = blockLink (blocks h) (Layer.cross β) x y := by
  rw [across,← (planeEquiv h).sum_comp (fun u => coupling (x u) (y u)),Fintype.sum_prod_type,
    Finset.mul_sum,Real.exp_sum]
  rfl

theorem energy_split (p : Copies N k) :
    torusEnergy (dyadicProjection k) p.1 + torusEnergy (dyadicProjection k) p.2 =
      ∑ z, (withinLayer (stack N k p z) + across (stack N k p z) (stack N k p (z+1))) := by
  rw [torusEnergy,torusEnergy,← Finset.sum_add_distrib,← (coord k).sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [withinLayer,across,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [show coord k (z,u) = point z u from rfl,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [point_next,point_horizontal,point_vertical,stack_apply,coupling]
  ring

def doubleWeight (β : ℝ) (p : Copies N k) : ℝ :=
  torusWeight β (dyadicProjection k) p.1 * torusWeight β (dyadicProjection k) p.2

theorem continuous_doubleWeight (N : ℕ+) (k : ℕ) (β : ℝ) :
    Continuous (doubleWeight (N := N) (k := k) β) :=
  ((continuous_torusWeight N β _).comp continuous_fst).mul
    ((continuous_torusWeight N β _).comp continuous_snd)

theorem doubleWeight_eq (h : 2^(k+2) = d*Q) (β : ℝ) (p : Copies N k) :
    doubleWeight β p =
      cyclic (layerWeight β) (blockLink (blocks h) (Layer.cross β)) (stack N k p) := by
  rw [doubleWeight,torusWeight,torusWeight,← Real.exp_add,← mul_add,energy_split,
    Finset.mul_sum,Real.exp_sum,cyclic]
  exact Finset.prod_congr rfl fun z _ => by rw [mul_add,Real.exp_add,across_eq h]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile
end
