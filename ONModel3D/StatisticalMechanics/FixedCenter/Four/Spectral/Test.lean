module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Definition
import Mathlib.Tactic

/-! Norm bounds and the second-moment matrices used in the spectral tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information

theorem norm_dual {Q : I → T → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hQ : ∀ w : I → ℝ, ∑ x, (∑ i, w i * Q i x)^2 ≤ c * ∑ i, w i ^ 2)
    (v : T → ℝ) : ∑ i, (∑ x, Q i x * v x)^2 ≤ c * ∑ x, v x ^ 2 := by
  let b (i : I) := ∑ x, Q i x * v x
  have he : (∑ i, b i ^ 2) = ∑ x, (∑ i, b i * Q i x) * v x := by
    simp only [sq, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, b]
  change ∑ i, b i ^ 2 ≤ _
  rcases (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (b i)).eq_or_lt with h | h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_left _ h
  rw [← sq, he]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [← he]
  exact (mul_le_mul_of_nonneg_right (hQ b)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (by ring)

theorem Contract.norm {Q : I → T → ℝ} (hQ : Contract Q) (v : T → ℝ) :
    ∑ i, (∑ x, Q i x * v x)^2 ≤ ∑ x, v x ^ 2 := by
  simpa only [one_mul] using norm_dual (Q := Q) zero_le_one
    (fun w => (hQ w).trans_eq (one_mul _).symm) v

theorem Contract.row {Q : I → T → ℝ} (hQ : Contract Q) (i : I) :
    ∑ x, Q i x ^ 2 ≤ 1 := by
  classical
  simpa [Pi.single_apply] using hQ (Pi.single i 1)

theorem difference_norm {k R : ℕ} (hR : 0 < R) (v : DyadicTorus k → ℝ) :
    ∑ x, ((difference R).mulVec v x)^2 ≤ 4 * ∑ x, v x ^ 2 :=
  norm_dual (by norm_num) (Record.defect_norm_le hR) v

variable {Ω : Type} [TopologicalSpace Ω]

def gram (E : Expectation Ω) (W : T → Ω → ℝ) : Matrix T T ℝ :=
  Matrix.of fun x y => E (fun ω => W x ω * W y ω)

theorem gram_form (E : Expectation Ω) {W : T → Ω → ℝ} (hW : ∀ x, Continuous (W x))
    (q : T → ℝ) :
    q ⬝ᵥ (gram E W *ᵥ q) = E (fun ω => (∑ x, q x * W x ω)^2) := by
  have hc (i j : T) : Continuous (fun ω => q i * q j * (W i ω * W j ω)) :=
    ((hW i).mul (hW j)).const_mul _
  have he (ω : Ω) : (∑ x, q x * W x ω)^2 =
      ∑ i, ∑ j, q i * q j * (W i ω * W j ω) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [he]
  rw [E.sum _ (fun i => continuous_finsetSum _ (fun j _ => hc i j))]
  simp only [E.sum _ (hc _), Matrix.mulVec, dotProduct, gram, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [E.mul (F := fun ω => W i ω * W j ω) _ ((hW i).mul (hW j))]

  ring

theorem gram_posSemidef (E : Expectation Ω) {W : T → Ω → ℝ} (hW : ∀ x, Continuous (W x)) :
    (gram E W).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.IsHermitian.ext fun i j => ?_,
    fun q => ?_⟩
  · simp only [star_trivial, gram, Matrix.of_apply, mul_comm (W j _)]
  rw [star_trivial, gram_form E hW]
  exact E.const_le ((continuous_finsetSum _ fun i _ => (hW i).const_mul _).pow 2)
    fun _ => sq_nonneg _

open Record

variable [DecidableEq T] {H : Precise.Config T N → ℝ}

/-- Conditional expectation retaining the pendants as well as the lattice. -/
def observed (hab : a ≠ b) (hH : Continuous H) (S : Finset (Vertex T))
    (σ : Precise.Config T N) : Expectation (Precise.Config T N) where
  val F := look hab H F S σ
  map_const c := look_const hab hH c σ
  map_add hF hG := look_add hab hH hF hG σ
  map_mul c {_} _ := look_const_mul hab c σ
  map_pos {F} hF hp := by
    rw [look_eq_tilted]
    let μ := (fresh (Vertex T) N).tilted fun q => H (graft hab S σ q.1 q.2)
    have : IsProbabilityMeasure μ :=
      isProbabilityMeasure_tilted (integrable_continuous (continuous_section hab hH S σ).rexp)
    exact (Expectation.prior μ).pos (continuous_section hab hF S σ) fun _ => hp _
  map_le hF hG h := by
    rw [look_eq_tilted, look_eq_tilted]
    let μ := (fresh (Vertex T) N).tilted fun q => H (graft hab S σ q.1 q.2)
    have : IsProbabilityMeasure μ :=
      isProbabilityMeasure_tilted (integrable_continuous (continuous_section hab hH S σ).rexp)
    exact integral_mono (integrable_continuous (continuous_section hab hF S σ))
      (integrable_continuous (continuous_section hab hG S σ)) fun _ => h _

theorem transverse_posSemidef (hab : a ≠ b) (hH : Continuous H)
    (S : Finset (Vertex T)) (σ : Precise.Config T N) :
    (transverse hab H S σ).PosSemidef :=
  gram_posSemidef (observed hab hH S σ)
    (W := fun x τ => (τ (.inr x)).val b)
    (fun _ => (Compare.continuous_coordinate b).comp (continuous_apply _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
