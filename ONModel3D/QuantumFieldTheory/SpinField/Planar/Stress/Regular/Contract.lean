module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Matching
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit

/-!
# Signed finite words with a cost for each leg

The absolute value is taken after integration. Replacing coefficients
by their absolute values uses positivity of spin moments. The resulting
same-color pairing bound requires costs only for distinct labels, so a
marked site never pays for its own variance.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology
open MeasureTheory NonGaussian NonGaussian.Pairing

namespace SmallWindow

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ}

/-- One finite scalar observable before selecting a coordinate. -/
structure Leg where
  sites : Finset Site
  coeff : Site → ℝ

namespace Leg

def read (X : Leg) (i : Fin (2 : ℕ+).val) (σ : SpinConfiguration 2) : ℝ :=
  ∑ y ∈ X.sites, X.coeff y * (σ y).val i

def positive (X : Leg) : Leg := ⟨X.sites, fun y => |X.coeff y|⟩

def pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (X Y : Leg) : ℝ :=
  ∫ σ, X.positive.read 0 σ * Y.positive.read 0 σ ∂ν.toMeasure

theorem continuous_read (X : Leg) (i : Fin (2 : ℕ+).val) : Continuous (X.read i) := by
  unfold read
  simpa only [weightedSpin_apply] using continuous_weightedSpin_apply 2 X.sites X.coeff i

private def extend (X : Leg) (y : Site) : ℝ := if y ∈ X.sites then X.coeff y else 0

private theorem read_extend {Y : Finset Site} {X : Leg} (h : X.sites ⊆ Y)
    (i : Fin (2 : ℕ+).val) (σ : SpinConfiguration 2) :
    weightedSpin Y X.extend σ i = X.read i σ := by
  simp only [weightedSpin_apply, extend, ite_mul, zero_mul, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr h, read]

private theorem positive_extend (X : Leg) (y : Site) : X.positive.extend y = |X.extend y| := by
  change (if y ∈ X.sites then |X.coeff y| else 0) = |if y ∈ X.sites then X.coeff y else 0|
  split <;> simp

private theorem abs_integral_le (hp : HasPositiveSpinMoments ν)
    (Y : Finset Site) (l : Fin n → Fin (2 : ℕ+).val) (c : Fin n → Site → ℝ) :
    |∫ σ, ∏ i, weightedSpin Y (c i) σ (l i) ∂ν.toMeasure| ≤
      ∫ σ, ∏ i, weightedSpin Y (fun y => |c i y|) σ (l i) ∂ν.toMeasure := by
  rw [integral_product_weightedSpin, integral_product_weightedSpin]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [abs_mul, abs_of_nonneg (hp _ _ _), Finset.abs_prod]

/-- Independently supported signed legs, with an off-diagonal pairing budget. -/
theorem wick (hν : IsFreeBoundaryState betaChi ν)
    (X : Fin n → Leg) (l : Fin n → Fin (2 : ℕ+).val) {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i j, i < j → pair ν (X i) (X j) ≤ d i * d j) :
    |∫ σ, ∏ i, (X i).read (l i) σ ∂ν.toMeasure| ≤
      ((n : ℝ) + 1) ^ n * ∏ i, d i := by
  let Y := Finset.univ.biUnion fun i => (X i).sites
  let c (i : Fin n) := (X i).extend
  let q (i : Fin n) := (X i).positive.extend
  have hy (i) : (X i).sites ⊆ Y := Finset.subset_biUnion_of_mem
    (fun j => (X j).sites) (Finset.mem_univ i)
  have hc (i : Fin n) (y : Site) (_ : y ∈ Y) : 0 ≤ q i y := by
    dsimp only [q]
    rw [positive_extend]
    exact abs_nonneg _
  have h := Mesh.input_of_free hν
  have hab := abs_integral_le h.positive Y l c
  have hq : (fun i y => |c i y|) = q := by
    funext i y
    exact (positive_extend _ _).symm
  have ha : |∫ σ, ∏ i, (X i).read (l i) σ ∂ν.toMeasure| ≤
      ∫ σ, ∏ i, weightedSpin Y (q i) σ (l i) ∂ν.toMeasure := by
    have heq (i σ) : weightedSpin Y (c i) σ (l i) = (X i).read (l i) σ :=
      read_extend (hy i) _ _
    have heq' (i : Fin n) : (fun y => |c i y|) = q i := congrFun hq i
    simpa only [heq, heq'] using hab
  refine ha.trans ((weighted_le_sameColor h.symmetric h.positive
    (opposite_of_free hν) hc l Finset.univ).trans ?_)
  have hn (i j) : 0 ≤ sameColor l (weightedPair ν Y q) i j := by
    unfold sameColor
    split
    · exact weightedPair_nonneg h.positive hc i j
    · exact le_rfl
  have hb (i j) (hij : i < j) :
      1 * 1 * sameColor l (weightedPair ν Y q) i j ≤ d i * d j := by
    rw [one_mul, one_mul]
    unfold sameColor
    split
    · have hi (k σ) : weightedSpin Y (q k) σ 0 = (X k).positive.read 0 σ :=
        read_extend (X := (X k).positive) (hy k) _ _
      simpa only [pair, weightedPair, hi] using he i j hij
    · exact mul_nonneg (hd i) (hd j)
  simpa only [Finset.prod_const_one, one_mul, Fintype.card_fin, Finset.prod_mul_distrib,
    Fin.prod_const] using Insertion.Wick.weighted_pairs hn (fun _ => zero_le_one) hd hb Finset.univ

end Leg

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
