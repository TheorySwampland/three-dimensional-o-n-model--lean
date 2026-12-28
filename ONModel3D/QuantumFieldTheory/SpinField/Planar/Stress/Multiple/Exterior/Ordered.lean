module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Norm

/-!
# Exterior cost for the finite point-splitting polynomial

At a minimal separation δ the reflected norm loses at most two
inverse powers of δ per magnetic point. The chart contributes only
its third power, independently of the number of magnetic points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior

open Filter Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial Fixed.Construction
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a r : ℝ}
    {ι X E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ι → ℝ} {C : ℝ} {d : ℕ} {F : (ι → ℝ) → X → E}

open Stress.Geometry Insertion Insertion.Radial

variable {q δ : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}

theorem measure_ordered (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hq : 0 < q) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 2 ≤ q * radius (y i - x)) :
    ‖Expansion.measure (magneticExtension K) Δ l q x y‖ ≤
      q ^ 3 * (Wick.count n * orderedWeight Δ x y) := by
  have hc := magneticExtension_conformal hν hS h
  have ht := Wick.exterior hq hd
  have he := Wick.majorant_le hν hS h
    (G := magneticExtension K) (fun m l y _ => congrFun (magneticExtension_spin K m l) y)
    hq x l y hy hd
  have hi := magnify_injective (p := (x,y)) hq hy
  have hm : 0 ≤ majorant (magneticExtension K) Δ l (magnify q (x,y)) := by
    rw [majorant_state hc l hi ht]
    positivity
  have hw := orderedWeight_nonneg Δ x y
  have hn : 0 ≤ Wick.count n := by unfold Wick.count; positivity
  rw [Expansion.measure_norm hc hq l hy ht, ← Expansion.inverse_scale hq Δ n,
    Wick.scale_eq hq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_of_sq_le_sq ?_ (mul_nonneg hn hw)
  rw [mul_pow, Real.sq_sqrt hm]
  exact he

theorem inv_power {v c : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1) (hv : δ ≤ v)
    (hc : -2 ≤ c) (hc' : c ≤ 0) : v ^ c ≤ (δ⁻¹)^2 := by
  refine (Real.rpow_le_rpow_of_nonpos hδ hv hc').trans
    ((Real.rpow_le_rpow_of_exponent_ge hδ h₁ hc).trans_eq ?_)
  rw [Real.rpow_neg hδ.le, Real.rpow_two, inv_pow]

theorem ordered_le (hΔ : 0 ≤ Δ) (hu : Δ ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hc : ∀ i, δ ≤ radius (y i - x))
    (hp : ∀ i j, i ≠ j → δ ≤ radius (y i - y j)) :
    orderedWeight Δ x y ≤ (((n:ℝ) + 2) * (δ⁻¹)^2)^n := by
  let R := (δ⁻¹)^2
  have hr : 1 ≤ R := one_le_pow₀ ((one_le_inv₀ hδ).mpr h₁)
  have hR := zero_le_one.trans hr
  have hb i : radius (y i - x) ^ (-Δ) ≤ R :=
    inv_power hδ h₁ (hc i) (by linarith) (by linarith)
  have hs (i : Fin n) :
      (∑ j ∈ Finset.univ.filter (i < ·), radius (y i - y j) ^ (-2*Δ)) ≤ ↑n * R := by
    refine (Finset.sum_le_sum (g := fun _ => R) (fun j hj =>
      inv_power hδ h₁ (hp i j (Finset.mem_filter.mp hj).2.ne) (by linarith)
        (by linarith))).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => hR)).trans_eq ?_
    simp
  have hpos (z : Point 2) (b : ℝ) : 0 ≤ radius z ^ b :=
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  unfold orderedWeight
  calc
    _ ≤ ∏ _i : Fin n, ((n:ℝ) + 2) * R := by
      refine Finset.prod_le_prod₀ (fun i _ => add_nonneg (add_nonneg zero_le_one
        (hpos _ _)) (Finset.sum_nonneg fun _ _ => hpos _ _)) ?_
      intro i _
      linarith only [hb i, hs i, hr]
    _ = _ := by simp [R]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior
end
