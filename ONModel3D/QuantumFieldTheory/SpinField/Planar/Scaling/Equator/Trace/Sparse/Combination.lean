module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Divergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Decay
import Mathlib.Tactic.Abel

/-! # Bounded sums of translated local spin derivatives -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

open QFTInfra.LatticeMaximalCorrelation (shift_sum shift_smul)

def combination {m : ℕ} (a : Fin m → ℝ) (z : Fin m → Site) (F : Fin m → Observable) :
    Observable := ∑ j, a j • shift (z j) (F j)

variable {m : ℕ} {a : Fin m → ℝ} {z : Fin m → Site} {F : Fin m → Observable}

theorem combination_local (hf : ∀ j, Localized (F j)) (hz : ∀ j, 0 ≤ z j 0)
    (a : Fin m → ℝ) : Localized (combination a z F) :=
  Localized.sum fun j _ => ((hf j).move (hz j)).smul _

theorem combination_incr (a : Fin m → ℝ) (z : Fin m → Site) (F : Fin m → Observable)
    (i : Fin 3) :
    incr (step i) (combination a z F) =
      combination a z (fun j => incr (step i) (F j)) := by
  rw [combination,incr,shift_sum,← Finset.sum_sub_distrib,combination]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shift_smul,shift_incr,incr,smul_sub]

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem slope_sub (hx : Localized X) (hy : Localized Y) (i : Fin 3) (hd : 0 < d) :
    slope ν d i X ≤ size ν (gap d) (X-Y) + slope ν d i Y := by
  have he : incr (step i) X = incr (step i) (X-Y) + incr (step i) Y := by
    simp only [incr,shift_sub]
    abel
  unfold slope
  rw [he]
  refine (mul_le_mul_of_nonneg_left (size_add hν ((hx.sub hy).step i) (hy.step i) _)
    (Nat.cast_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (gradient hν (hx.sub hy) i hd) le_rfl

theorem slope_combination (hf : ∀ j, Localized (F j)) (hz : ∀ j, 0 ≤ z j 0)
    (a : Fin m → ℝ) (i : Fin 3) (d : ℕ) :
    slope ν d i (combination a z F) ≤ ∑ j, |a j| * slope ν d i (F j) := by
  unfold slope
  rw [combination_incr,combination]
  refine (mul_le_mul_of_nonneg_left (size_sum hν (s := Finset.univ)
    (fun j _ => (((hf j).step i).move (hz j)).smul (a j)) _) (Nat.cast_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [size_smul,mul_left_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (forward hν ((hf j).step i) (hz j) _) (Nat.cast_nonneg _)) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
