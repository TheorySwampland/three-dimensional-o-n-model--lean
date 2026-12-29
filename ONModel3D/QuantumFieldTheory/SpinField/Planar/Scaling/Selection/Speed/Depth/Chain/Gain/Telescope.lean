module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Tower.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Tail
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Sum the increment predictions and the remaining endpoint.
The outer weighted sum uses exactly the number of sites in the coarse box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

theorem telescope (L q : ℕ) (F : Observable) (A : ℕ → Observable)
    (hf : Continuous F) (ha : ∀ n, Continuous (A n)) :
    projected L (F*A 0) ≤
      (∑ n ∈ Finset.range q, projected L (F*(A n - A (n+1)))) + projected L (F*A q) := by
  let U (n : ℕ) := F*(A n - A (n+1))
  have hu (n : ℕ) : Continuous (U n) := hf.mul ((ha n).sub (ha (n+1)))
  have hs : Continuous (∑ n ∈ Finset.range q, U n) := by
    rw [show (∑ n ∈ Finset.range q, U n) = fun σ => ∑ n ∈ Finset.range q, U n σ by
      funext σ
      rw [Finset.sum_apply]]
    exact continuous_finsetSum _ fun n _ => hu n
  have he : (∑ n ∈ Finset.range q, U n) + F*A q = F*A 0 := by
    dsimp only [U]
    rw [← Finset.mul_sum,Finset.sum_range_sub',← mul_add,sub_add_cancel]
  calc
    _ = projected L ((∑ n ∈ Finset.range q, U n) + F*A q) := congrArg (projected L) he.symm
    _ ≤ _ := (projected_add L hs (hf.mul (ha q))).trans
      (add_le_add (projected_sum L _ U fun n _ => hu n) le_rfl)

theorem finish {α C D ε z d : ℝ} {m : ℕ} (L q : ℕ) (F : Observable)
    (A : ℕ → Observable) (hf : Continuous F) (ha : ∀ n, Continuous (A n)) (hd : 0 ≤ d)
    (hε : C * (∑ n ∈ Finset.range q, cost α n) / width m + D * factor α q ≤ ε)
    (hinc : ∀ n < q, |z| * projected L (F*(A n - A (n+1))) ≤ C*d*cost α n/width m)
    (hend : |z| * projected L (F*A q) ≤ D*d*factor α q) :
    |z| * projected L (F*A 0) ≤ ε*d := by
  calc
    _ ≤ |z| * ((∑ n ∈ Finset.range q, projected L (F*(A n - A (n+1)))) + projected L (F*A q)) :=
      mul_le_mul_of_nonneg_left (telescope L q F A hf ha) (abs_nonneg z)
    _ = (∑ n ∈ Finset.range q, |z| * projected L (F*(A n - A (n+1)))) +
      |z| * projected L (F*A q) := by rw [mul_add,Finset.mul_sum]
    _ ≤ (∑ n ∈ Finset.range q, C*d*cost α n/width m) + D*d*factor α q :=
      add_le_add (Finset.sum_le_sum fun n hn => hinc n (Finset.mem_range.mp hn)) hend
    _ = (C*d/width m) * (∑ n ∈ Finset.range q, cost α n) + D*d*factor α q := by
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (C * (∑ n ∈ Finset.range q, cost α n) / width m + D*factor α q)*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hε hd

theorem sum_gradient {W ε z d : ℝ} {m : ℕ} (L : ℕ) (B : Site → Observable) (w : Site → ℝ)
    (hW : 0 ≤ W) (hε : 0 ≤ ε) (hd : 0 ≤ d)
    (hc : ∀ i ∈ box m, Continuous (B i)) (hw : ∀ i ∈ box m, |w i| ≤ W/(width m:ℝ)^3)
    (hb : ∀ i ∈ box m, w i ≠ 0 → |z| * projected L (B i) ≤ ε*d) :
    projected L (∑ i ∈ box m, (w i*z) • B i) ≤ W*ε*d := by
  have hwidth : 0 < (width m : ℝ) := Nat.cast_pos.mpr (width_pos _)
  calc
    _ ≤ ∑ i ∈ box m, projected L ((w i*z) • B i) :=
      projected_sum L _ _ fun i hi => continuous_const.smul (hc i hi)
    _ ≤ ∑ _i ∈ box m, (W/(width m:ℝ)^3)*(ε*d) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [projected_smul,abs_mul,mul_assoc]
      by_cases h : w i = 0
      · rw [h,abs_zero,zero_mul]
        positivity
      · exact mul_le_mul (hw i hi) (hb i hi h)
          (mul_nonneg (abs_nonneg _) (projected_nonneg L _)) (by positivity)
    _ = ((box m).card:ℝ)*((W/(width m:ℝ)^3)*(ε*d)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ = _ := by
      have hcard : ((box m).card:ℝ) = (width m:ℝ)^3 := by
        rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card,width,Nat.cast_pow]
      rw [hcard]
      field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
