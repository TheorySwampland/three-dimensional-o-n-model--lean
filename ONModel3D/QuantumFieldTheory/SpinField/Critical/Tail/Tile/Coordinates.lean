module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Grid

/-! Coordinates for a dyadic torus as a cyclic sequence of square
layers. Within one layer, the translated square blocks cover each
site exactly once, including the last block at the periodic seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Layer
open scoped ENNReal Topology InnerProductSpace

variable {N : ℕ+}

abbrev Height (k : ℕ) := ZMod (2^(k+2))

abbrev Plane (k : ℕ) := Height k × Height k

variable {k d Q : ℕ}

def point (z : Height k) (u : Plane k) : DyadicTorus k :=
  ![z - 2^(k+1),u.1 - 2^(k+1),u.2 - 2^(k+1)]

def coord (k : ℕ) : Height k × Plane k ≃ DyadicTorus k where
  toFun p := point p.1 p.2
  invFun x := (x 0 + 2^(k+1),x 1 + 2^(k+1),x 2 + 2^(k+1))
  left_inv p := by simp [point]
  right_inv x := by
    funext i
    fin_cases i <;> simp [point]

theorem point_next (z : Height k) (u : Plane k) :
    point z u + dyadicProjection k (Pi.single 0 1) = point (z+1) u := by
  rw [dyadicProjection_step]
  funext i
  fin_cases i <;> simp [point]
  ring

theorem point_horizontal (z : Height k) (u : Plane k) :
    point z u + dyadicProjection k (Pi.single 1 1) = point z (u.1+1,u.2) := by
  rw [dyadicProjection_step]
  funext i
  fin_cases i <;> simp [point]
  ring

theorem point_vertical (z : Height k) (u : Plane k) :
    point z u + dyadicProjection k (Pi.single 2 1) = point z (u.1,u.2+1) := by
  rw [dyadicProjection_step]
  funext i
  fin_cases i <;> simp [point]
  ring

def residue (h : 2^(k+2) = d*Q) : Fin (d*Q) ≃ Height k where
  toFun x := (x.val : Height k)
  invFun z := ⟨z.val,by rw [← h]; exact ZMod.val_lt z⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt (by rw [h]; exact x.isLt))
  right_inv z := ZMod.natCast_zmod_val z

def strip (h : 2^(k+2) = d*Q) : Fin d × Fin Q ≃ Height k :=
  finProdFinEquiv.trans (residue h)

def planeEquiv (h : 2^(k+2) = d*Q) : Fin (d*d) × Cell Q ≃ Plane k :=
  (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Cell Q))).trans
    ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (strip h) (strip h)))

theorem strip_apply (h : 2^(k+2) = d*Q) (x : Fin d) (y : Fin Q) :
    strip h (x,y) = (x.val : Height k)*Q + y.val := by
  change ((finProdFinEquiv (x,y)).val : Height k) = _
  rw [finProdFinEquiv_apply_val,Nat.cast_add,Nat.cast_mul]
  ring

theorem planeEquiv_apply (h : 2^(k+2) = d*Q) (j : Fin (d*d)) (x : Cell Q) :
    planeEquiv h (j,x) =
      (strip h ((finProdFinEquiv.symm j).1,x.1),strip h ((finProdFinEquiv.symm j).2,x.2)) :=
  rfl

theorem projection_read (h : 2^(k+2) = d*Q) (z : Height k) (j : Fin (d*d)) (x : Cell Q) :
    dyadicProjection k (origin k Q d z j + offset x) = point z (planeEquiv h (j,x)) := by
  rw [planeEquiv_apply,strip_apply,strip_apply]
  unfold origin
  generalize finProdFinEquiv.symm j = p
  funext i
  fin_cases i <;> simp [dyadicProjection,offset,point] <;> ring

theorem projection_next (h : 2^(k+2) = d*Q) (z : Height k) (j : Fin (d*d)) (x : Cell Q) :
    dyadicProjection k (origin k Q d z j + step + offset x) =
      point (z+1) (planeEquiv h (j,x)) := by
  rw [add_right_comm,map_add,projection_read h]
  exact point_next _ _

abbrev State (N : ℕ+) (k : ℕ) := Plane k → Spin N × Spin N

def blocks (h : 2^(k+2) = d*Q) (s : State N k) (j : Fin (d*d)) : Patch N Q :=
  fun x => s (planeEquiv h (j,x))

theorem continuous_blocks (N : ℕ+) (h : 2^(k+2) = d*Q) :
    Continuous (blocks (N := N) h) :=
  continuous_pi fun j => continuous_pi fun x => continuous_apply (planeEquiv h (j,x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Tile
end
