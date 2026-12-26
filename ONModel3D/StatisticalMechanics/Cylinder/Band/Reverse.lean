module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Select
public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Definition
import Mathlib.Tactic

/-! Reversing the second temporal difference contributes the sign
(-1)^k at every insertion. The second batch has even cardinality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open Cyclic (coeff)
open Finset

variable {N L : ℕ+}

theorem coeff_rev (k : ℕ) (j : Fin (k+1)) : (-1:ℝ)^k * coeff k j.rev = coeff k j := by
  have h : j.rev.val = k-j.val := by rw [Fin.val_rev]; omega
  rw [coeff,coeff,h,Nat.choose_symm (by omega),← mul_assoc,← pow_add,
    show k+(k-(k-j.val)) = k-j.val + 2*j.val by omega,pow_add,pow_mul]
  norm_num

def origin (L : ℕ+) (d : ℕ) (q : Bool) (j : ℕ) : Cube L :=
  (if q then ((L.val/2 : ℕ) : ZMod L.val) else 0, ((j*d:ℕ) : ZMod L.val),0)

theorem forward (i : Fin N) (k d j : ℕ) (σ : Cube L → Spin N) :
    W i k (spot L (j*d)) (fun p => Periodic.slice (p.val : ZMod L.val) σ) =
      temporal i k (origin L d false j) σ := by
  simp [W,spot,Periodic.slice,temporal,origin,advance,component,coeff]

theorem backward (i : Fin N) (k d j : ℕ) (σ : Cube L → Spin N) :
    W i k (spot L (j*d))
      (fun p => Periodic.slice ((↑(L.val/2 + 2*k) - p.val) : ZMod L.val) σ) =
      (-1:ℝ)^k * temporal i k (origin L d true j) σ := by
  rw [W,temporal,mul_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun p => ?_
  have hp : p.val + p.rev.val = k := by rw [Fin.val_rev]; omega
  have ht : (↑(L.val/2+2*k) - ↑(2*p.val) : ZMod L.val) =
      ↑(L.val/2) + ↑(2*p.rev.val) := by
    apply sub_eq_iff_eq_add.mpr
    rw [← Nat.cast_add,← Nat.cast_add]
    exact congrArg Nat.cast (by omega : L.val/2+2*k = L.val/2 + 2*p.rev.val + 2*p.val)
  rw [← mul_assoc,show Fin.revPerm p = p.rev from rfl,coeff_rev]
  simp only [Periodic.slice,ht,spot,origin,advance,component,coeff]
  simp

theorem double_eq (i : Fin N) (k d a : ℕ) (σ : Cube L → Spin N) :
    Slab.double i k d a σ =
      ∏ p : Bool × Fin (2*a), temporal i k (origin L d p.1 p.2.val) σ := by
  simp only [Slab.double,batch,forward,backward,prod_mul_distrib,prod_const,card_range]
  have he : ((-1:ℝ)^k)^(2*a) = 1 := by
    rw [← pow_mul,show k*(2*a) = 2*(k*a) by ring,pow_mul]
    norm_num
  rw [he,one_mul,Fintype.prod_prod_type,Fintype.prod_bool,mul_comm]
  rw [Finset.prod_range,Finset.prod_range]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
