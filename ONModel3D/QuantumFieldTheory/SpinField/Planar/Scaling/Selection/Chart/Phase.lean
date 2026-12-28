module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Normalize
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Abel

/-! Extract the contribution of the signed integer periods before summing the insertion rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Phase

open Filter Finset
open scoped Topology

variable {G V U : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {M : G →L[ℝ] G}

section
variable {R : Type*} [Ring R]

def along (x : R) : ℤ → R
  | .ofNat n => x ^ n
  | .negSucc n => Ring.inverse x ^ (n+1)

def geometric (x : R) : ℤ → R
  | .ofNat n => ∑ i ∈ range n, x ^ i
  | .negSucc n => -(Ring.inverse x ^ (n+1) * ∑ i ∈ range (n+1), x ^ i)

theorem along_eq {x : R} (hx : IsUnit x) (n : ℤ) :
    along x n = 1 + geometric x n * (x-1) := by
  cases n with
  | ofNat n =>
    rw [along,geometric,geom_sum_mul,add_sub_cancel]
  | negSucc n =>
    have h : Ring.inverse x ^ (n+1) * x ^ (n+1) = 1 := by
      obtain ⟨v,rfl⟩ := hx
      rw [Ring.inverse_unit,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,
        ← Units.val_mul,inv_pow,inv_mul_cancel,Units.val_one]
    rw [along,geometric,neg_mul,mul_assoc,geom_sum_mul,mul_sub,h,mul_one]
    abel

end

def folded (Y : G →L[ℝ] V) (M : G →L[ℝ] G) (n : ℤ) : G →L[ℝ] V :=
  Y.comp (along (1+M) n)

def paid (Y : G →L[ℝ] V) (M : G →L[ℝ] G) (n : ℤ) : G →L[ℝ] V :=
  -(Y.comp (geometric (1+M) n))

theorem phase (L : V →L[ℝ] U) (Y : G →L[ℝ] V) (h : IsUnit (1+M)) (n : ℤ) :
    L.comp (folded Y M n) + (L.comp (paid Y M n)).comp M = L.comp Y := by
  ext x
  rw [folded,paid,along_eq h,add_sub_cancel_left]
  change L (Y (x + geometric (1+M) n (M x))) + L (-Y (geometric (1+M) n (M x))) = L (Y x)
  rw [map_add,map_add,map_neg,add_neg_cancel_right]

def multiplier (L : V →L[ℝ] U) (M : G →L[ℝ] G) :
    (G →L[ℝ] V) →L[ℝ] (G →L[ℝ] U) :=
  ((ContinuousLinearMap.compL ℝ G G U).flip M).comp (ContinuousLinearMap.compL ℝ G V U L)

/-- No bound uniform in the integer period is needed to identify the two sums.
They can converge in distinct spaces separated by the restriction L. -/
theorem total {ι : Type*} (L : V →L[ℝ] U) (Y : ι → G →L[ℝ] V) (n : ι → ℤ)
    (h : IsUnit (1+M)) {D A : G →L[ℝ] U} {C : G →L[ℝ] V}
    (hD : HasSum (fun i => L.comp (folded (Y i) M (n i))) D)
    (hA : HasSum (fun i => L.comp (Y i)) A)
    (hC : HasSum (fun i => paid (Y i) M (n i)) C) :
    D + (L.comp C).comp M = A := by
  have ht := hD.add ((multiplier L M).hasSum hC)
  apply ht.unique
  convert hA using 1
  exact funext fun i => phase L (Y i) h (n i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Phase
end
