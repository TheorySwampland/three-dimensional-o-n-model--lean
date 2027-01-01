module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Forward
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Test an inner wall under any larger free box. The second observable may use every site outside the strict interior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real
open Critical MeasureTheory StatisticalMechanics NonGaussian Stress.Fixed Stress.Fixed.Construction
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {I : Type} [Fintype I] {m n : ℕ} {X Y : Observable} {K C δ : ℝ}

theorem box_average (hn : 0 < n) (hm : m ≤ n) (hx : IsBoundedObservable X) :
    (∫ σ, X σ ∂(freeCube n).toMeasure) =
      ∫ σ, gibbsAverage (box (m-1)) X σ ∂(freeCube n).toMeasure := by
  have hp : PreservesWall (freeCube n) n := wallKernel_preserves hn
  have he := gibbsAverage_tower (Critical.Cut.box_subset (Nat.sub_le_sub_right hm 1)) hx
  rw [hp.integral (hx.integrable _),hp.integral ((hx.gibbsAverage (box (m-1))).integrable _),he]

theorem box_price (hn : 0 < n) (hm : m ≤ n) (hx : IsBoundedObservable X) :
    |∫ σ, X σ ∂(freeCube n).toMeasure| ≤ wallReading (freeCube n) X m := by
  rw [box_average hn hm hx]
  exact abs_integral_le_integral_abs

theorem box_external (hn : 0 < n) (hm : m ≤ n)
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y)
    (hs : DependsOn Y (box (m-1) : Set Site)ᶜ)
    (hc : ∀ σ, |Y σ| ≤ K) :
    |∫ σ, X σ * Y σ ∂(freeCube n).toMeasure| ≤ wallReading (freeCube n) X m * K := by
  have he (σ : Ω) (u : Pattern 2 (box (m-1))) :
      Y (fillRegion (box (m-1)) σ u) = Y σ :=
    hs fun _ h => dite_eq_right h
  have h (σ : Ω) : gibbsAverage (box (m-1)) (fun τ => X τ * Y τ) σ =
      gibbsAverage (box (m-1)) X σ * Y σ := by
    simp only [gibbsAverage_finite hx.1,gibbsAverage_finite (hx.mul hy).1,
      ← integral_patternLaw,he,integral_mul_const]
  rw [box_average hn hm (hx.mul hy),wallReading,← integral_mul_const]
  simp_rw [h]
  have hb := hx.gibbsAverage (box (m-1))
  refine abs_integral_le_integral_abs.trans (integral_mono ((hb.mul hy).integrable _).abs
    ((hb.integrable _).abs.mul_const _) fun σ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hc σ) (abs_nonneg _)

theorem wall_sum (hn : 0 < n) (hm : m ≤ n)
    (f : I → Observable) (h : ∀ i, IsBoundedObservable (f i)) :
    prediction (∑ i, f i) n ≤ ∑ i, wallReading (freeCube n) (f i) m :=
  (prediction_finsetSum_le n f h univ).trans
    (sum_le_sum fun i _ => prediction_le_update hn hm (h i))

theorem free_error (hn : 0 < n) (hm : m ≤ n)
    (f : I → Observable) (h : ∀ i, IsBoundedObservable (f i)) (a : I → ℝ)
    (ha : ∀ i, |a i| ≤ 1) :
    |∫ σ, ∑ i, a i * f i σ ∂(freeCube n).toMeasure| ≤
      ∑ i, wallReading (freeCube n) (f i) m := by
  rw [integral_finsetSum _ (fun i _ => ((h i).integrable _).const_mul _)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [integral_const_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans (box_price hn hm (h i))

theorem free_shift (hn : 0 < n) (hm : m ≤ n) (hx : IsBoundedObservable X) :
    (∫ σ, X σ ∂(freeCube n).toMeasure) ≤ wallReading (freeCube n) X m :=
  (le_abs_self _).trans (box_price hn hm hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
