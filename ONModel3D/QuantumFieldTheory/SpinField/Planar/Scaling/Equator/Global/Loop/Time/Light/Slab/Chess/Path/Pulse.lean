module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Pulse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Extend
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Double
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # The signed open path probe is a displaced transfer insertion -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix

private theorem probe_sum {I : Type*} (odd : Bool) (m h p : ℕ) (F G : I → I → ℂ) :
    probe odd m h p F G =
      (∑ j ∈ Finset.range (100*m+1), (Frequency.test odd m).coeff j • pulse h p F G (j : ℤ)) -
      (∑ j ∈ Finset.range (100*m+1),
        (Frequency.phase odd * (Frequency.test odd m).coeff j) • pulse h p F G (-(j : ℤ))) := by
  funext x
  simp only [probe, Frequency.signed, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (Frequency.phase odd) ((Frequency.test odd m).coeff j), mul_assoc]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Close both ends by one transfer step, as a linear function of the path observable. -/
def sandwichPath (K : Matrix I I ℂ) (h : ℕ) :
    ((Fin (h+1) → I) → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) where
  toFun f := toEuclideanCLM (𝕜 := ℂ) (n := I) (K * openPath K h f * K)
  map_add' f g := by simp only [openPath_add, mul_add, add_mul, map_add]
  map_smul' c f := by simp only [openPath_smul, mul_smul_comm, smul_mul_assoc, map_smul, RingHom.id_apply]

private theorem pulse_forward (K X Y : Matrix I I ℂ) (hK : ∀ i j, K i j ≠ 0)
    (hXY : ∀ i j, ratio K X i j * ratio K Y i j = ratio K (X*Y) i j)
    (L j : ℕ) (hj : j < L) :
    let h := 4*L-1
    let p := 2*L-1
    let A := toEuclideanCLM (𝕜 := ℂ) (n := I) K
    let B := toEuclideanCLM (𝕜 := ℂ) (n := I) X
    let C := toEuclideanCLM (𝕜 := ℂ) (n := I) Y
    sandwichPath K h (pulse h p (ratio K X) (ratio K Y) (j : ℤ)) =
      A^(2*L-2*j) * B * A^(2*j) * C * A^(2*L) * A := by
  let h := 4*L-1
  let p := 2*L-1
  let A := toEuclideanCLM (𝕜 := ℂ) (n := I) K
  have hpos : p < h := by dsimp only [p, h]; omega
  have hmoved : ((p : ℤ)-2*(j : ℤ)).toNat = p-2*j := by omega
  have he : pulse h p (ratio K X) (ratio K Y) (j : ℤ) =
      fun x => atStep h (ratio K X) (p-2*j) x * atStep h (ratio K Y) p x := by
    funext x
    rw [pulse, hmoved]
  have hword := openPath_two K X Y hK hXY h (p-2*j) p (Nat.sub_le _ _) hpos
  have hgap : p-(p-2*j) = 2*j := by dsimp only [p]; omega
  have hend : h-p = 2*L := by dsimp only [h, p]; omega
  have hleft : p-2*j+1 = 2*L-2*j := by dsimp only [p]; omega
  change toEuclideanCLM (𝕜 := ℂ) (n := I) (K * openPath K h (pulse h p (ratio K X) (ratio K Y) (j : ℤ)) * K) = _
  rw [he, hword, hgap, hend]
  simp only [map_mul, map_pow, mul_assoc]
  rw [← mul_assoc A (A^(p-2*j)), ← pow_succ' A (p-2*j), hleft]

private theorem pulse_reverse (K X Y : Matrix I I ℂ) (hK : ∀ i j, K i j ≠ 0)
    (hYX : ∀ i j, ratio K Y i j * ratio K X i j = ratio K (Y*X) i j)
    (L j : ℕ) (hj : j < L) :
    let h := 4*L-1
    let p := 2*L-1
    let A := toEuclideanCLM (𝕜 := ℂ) (n := I) K
    let B := toEuclideanCLM (𝕜 := ℂ) (n := I) X
    let C := toEuclideanCLM (𝕜 := ℂ) (n := I) Y
    sandwichPath K h (pulse h p (ratio K X) (ratio K Y) (-(j : ℤ))) =
      A^(2*L) * C * A^(2*j) * B * A^(2*L-2*j) * A := by
  let h := 4*L-1
  let p := 2*L-1
  let A := toEuclideanCLM (𝕜 := ℂ) (n := I) K
  have hpos : p+2*j < h := by dsimp only [p, h]; omega
  have hmoved : ((p : ℤ)-2*(-(j : ℤ))).toNat = p+2*j := by omega
  have he : pulse h p (ratio K X) (ratio K Y) (-(j : ℤ)) =
      fun x => atStep h (ratio K Y) p x * atStep h (ratio K X) (p+2*j) x := by
    funext x
    rw [pulse, hmoved, mul_comm]
  have hword := openPath_two K Y X hK hYX h p (p+2*j) (Nat.le_add_right _ _) hpos
  have hgap : (p+2*j)-p = 2*j := by omega
  have hend : h-(p+2*j) = 2*L-2*j := by dsimp only [h, p]; omega
  have hleft : p+1 = 2*L := by dsimp only [p]; omega
  change toEuclideanCLM (𝕜 := ℂ) (n := I) (K * openPath K h (pulse h p (ratio K X) (ratio K Y) (-(j : ℤ))) * K) = _
  rw [he, hword, hgap, hend]
  simp only [map_mul, map_pow, mul_assoc]
  rw [← mul_assoc A (A^p), ← pow_succ' A p, hleft]

/-- A signed probe of the two path insertions realizes the displaced test for the
two-step transfer, with one remaining transfer step on the right. -/
theorem probe_displaced (K X Y : Matrix I I ℂ) (hK : ∀ i j, K i j ≠ 0)
    (hXY : ∀ i j, ratio K X i j * ratio K Y i j = ratio K (X*Y) i j)
    (hYX : ∀ i j, ratio K Y i j * ratio K X i j = ratio K (Y*X) i j)
    (odd : Bool) (m L : ℕ) (hL : 100*m < L) :
    let h := 4*L-1
    let p := 2*L-1
    let A := toEuclideanCLM (𝕜 := ℂ) (n := I) K
    let B := toEuclideanCLM (𝕜 := ℂ) (n := I) X
    let C := toEuclideanCLM (𝕜 := ℂ) (n := I) Y
    toEuclideanCLM (𝕜 := ℂ) (n := I) (K * openPath K h (probe odd m h p (ratio K X) (ratio K Y)) * K) =
      Frequency.displaced (A^2) B C odd m L * A := by
  let h := 4*L-1
  let p := 2*L-1
  let A := toEuclideanCLM (𝕜 := ℂ) (n := I) K
  let B := toEuclideanCLM (𝕜 := ℂ) (n := I) X
  let C := toEuclideanCLM (𝕜 := ℂ) (n := I) Y
  change sandwichPath K h (probe odd m h p (ratio K X) (ratio K Y)) = _
  rw [probe_sum, map_sub, map_sum, map_sum, Frequency.displaced_square, sub_mul,
    Finset.sum_mul, Finset.sum_mul]
  simp only [map_smul, smul_mul_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < L := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hL
    rw [pulse_forward K X Y hK hXY L j hj']
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < L := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hL
    rw [pulse_reverse K X Y hK hYX L j hj']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
