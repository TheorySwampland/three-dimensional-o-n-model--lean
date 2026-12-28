module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Double

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

open Scaling NonGaussian NonGaussian.Pairing
open QFTInfra.Field.CorrelationFunction

namespace Insertion.Wick

/-! A pointwise majorant for the square of an exterior magnetic word.
The factors on both copies of an edge include the exact powers of the
radial change of units. -/

open Radial
open Scaling.Collision (powerKernel)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {r : ℝ}


theorem exterior (hr : 0 < r) {x : Point 2} {y : Config 2 n}
    (hd : ∀ i, 2 ≤ r * radius (y i - x)) (i : Fin n) :
    1 < radius (magnify r (x,y) i) := by
  rw [magnify, radius_smul hr.le]
  exact one_lt_two.trans_le (hd i)

theorem majorant_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hr : 0 < r) (x : Point 2) (l : Fin n → Fin 2) (y : Config 2 n)
    (hy : Function.Injective y) (hd : ∀ i, 2 ≤ r * radius (y i - x)) :
    ((r ^ Δ) ^ n) ^ 2 * majorant G Δ l (magnify r (x,y)) ≤
      (count n * orderedWeight Δ x y) ^ 2 := by
  let v := magnify r (x,y)
  let L := Fin.append l l
  let C := sameColor L fun i j => powerKernel Δ (doubled v i) (doubled v j)
  let a := factors Δ r v
  let d := doubledWeight Δ x y
  have he := external_distinct (magnify_injective hr (p := (x,y)) hy) (exterior hr hd)
  have hread : spin G (n+n) L (doubled v) = K (n+n) L (doubled v) :=
    hG (n+n) L _ he
  have hk : spin G (n+n) L (doubled v) ≤ pairSum C Finset.univ :=
    hread.trans_le (kernel hν hS h L (doubled v) he).2
  have hC : ∀ i j, 0 ≤ C i j := by
    intro i j
    unfold C sameColor powerKernel
    split
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
    · exact le_rfl

  have ha : ∀ i, 0 ≤ a i := factors_nonneg Δ hr v
  have hD : ∀ i, 0 ≤ d i := doubledWeight_nonneg Δ x y
  have edge (i j) (hij : i < j) : a i * a j * C i j ≤ d i * d j := by
    unfold C sameColor
    split
    · exact doubled_edge ((by norm_num : (0 : ℝ) < 1 / 2).trans h.lower) hr hd i j hij
    · rw [mul_zero]
      exact mul_nonneg (hD i) (hD j)
  calc
    _ = (∏ i, factors Δ r v i) * spin G (n+n) L (doubled v) := by
      rw [product_factors, mul_assoc]
      rfl
    _ ≤ (∏ i, a i) * pairSum C Finset.univ :=
      mul_le_mul_of_nonneg_left hk (Finset.prod_nonneg fun i _ => ha i)
    _ ≤ _ := (weighted_pairs hC ha hD edge Finset.univ).trans_eq (product_weight Δ x y)

/-- Exact cancellation of the scale factor for the magnetic legs. The
remaining prefactor has dimension three. -/
theorem scale_eq (hr : 0 < r) (Δ : ℝ) (n : ℕ) :
    r⁻¹ ^ (-(n : ℝ) * Δ - 3) = r ^ 3 * (r ^ Δ) ^ n := by
  rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_mul_natCast hr.le,
    ← Real.rpow_natCast r 3, ← Real.rpow_add hr]
  congr 1
  push_cast
  ring

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
