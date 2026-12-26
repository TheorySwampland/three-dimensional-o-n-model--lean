module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Geometry

/-! Ward sums and elementary properties under a fixed observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


structure Control {I : Type} [Fintype I] (d : Data I) (u h M z t L : ℝ) : Prop
    extends Geometry u M z t L where
  hpos : 0 < h
  basic : Basic d h
  sample : Sample d t L
  columns : Columns d u L

variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ}

def joint (d : Data I) (t L : ℝ) (i j : I) : ℝ :=
  d.H i j + t * L * d.K i j

def base (d : Data I) (i j : I) : ℝ := d.H i j ^ 2 / d.B i j

def charge (d : Data I) (t L : ℝ) (i j : I) : ℝ :=
  min (joint d t L i j ^ 2 / d.B i j) (base d i j + L * d.K i j)

variable (q : Control d u h M z t L)
include q

theorem Control.Ksum (i : I) : h * ∑ j, d.K i j = d.x i := by
  rw [Finset.mul_sum]
  exact q.basic.K_sum i

theorem Control.Kcol (j : I) : h * ∑ i, d.K i j = d.x j := by
  rw [← q.Ksum j]
  congr 1
  exact Finset.sum_congr rfl fun i _ => q.basic.K_symm i j

theorem Control.Hsum (i : I) : h * ∑ j, d.H i j = d.A i := by
  rw [Finset.mul_sum]
  exact q.basic.H_sum i

theorem Control.Kleft (i j : I) (hi : d.x i = 0) : d.K i j = 0 := by
  have hz : (∑ j, d.K i j) = 0 :=
    (mul_eq_zero.mp ((q.Ksum i).trans hi)).resolve_left q.hpos.ne'
  exact le_antisymm ((Finset.single_le_sum (f := fun j => d.K i j)
    (fun j _ => q.basic.K_nonneg i j) (Finset.mem_univ j)).trans_eq hz)
    (q.basic.K_nonneg i j)

theorem Control.Bpos (i j : I) (hi : 0 < d.x i) (hj : 0 < d.x j) :
    0 < d.B i j := by
  have hA := (pow_pos hi 4).trans_le (q.basic.A_lower i)
  exact pos_of_mul_pos_right ((mul_pos hA hj).trans_le (q.basic.B_minor i j))
    (by positivity)

theorem Control.joint_nonneg (i j : I) : 0 ≤ joint d t L i j :=
  add_nonneg (q.basic.H_nonneg i j)
    (mul_nonneg (mul_nonneg q.tpos.le q.Lpos.le) (q.basic.K_nonneg i j))

theorem Control.base_nonneg (i j : I) : 0 ≤ base d i j :=
  div_nonneg (sq_nonneg _) (q.basic.B_nonneg i j)

theorem Control.charge_nonneg (i j : I) : 0 ≤ charge d t L i j :=
  le_min (div_nonneg (sq_nonneg _) (q.basic.B_nonneg i j))
    (add_nonneg (q.base_nonneg i j) (mul_nonneg q.Lpos.le (q.basic.K_nonneg i j)))

theorem Control.base_le (i j : I) : base d i j ≤ charge d t L i j := by
  apply le_min
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (q.basic.H_nonneg i j)
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg q.tpos.le q.Lpos.le)
        (q.basic.K_nonneg i j))) 2) (q.basic.B_nonneg i j)
  · exact le_add_of_nonneg_right (mul_nonneg q.Lpos.le (q.basic.K_nonneg i j))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
