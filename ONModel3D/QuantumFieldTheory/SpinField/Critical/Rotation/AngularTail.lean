module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Insertion

/-! The angular cutoff has an endpoint constant fixed before choosing
the height, and only a square root of the variable scale on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {i : Fin 3}
  {h : Reflected M (coordinateFieldMirror i)} {k l : ℕ}
  {x : Config 2 k} {y : Config 2 l} {t : ℝ}

open NonzeroQFT

variable {μ : FieldLaw N} {V : PointFamily h K}

/-- Estimates for a single step of the actual operator on all words with
the given geometric clearance. -/
def AngularEstimate (A : Insertion V) (k : ℕ) (r L q₀ t B : ℝ) : Prop :=
  ∀ (j : Fin N) (a : Fin k → Fin N) (x : Config 2 k),
    Positive i x → (∀ p, r ≤ x p i) → (∀ p q, p ≠ q → r ≤ dist (x p) (x q)) →
    ‖V.vector (k+1) (Fin.cons j a) (prepend i t x)‖ ≤ L * Real.sqrt B ∧
    ∀ R : ℝ, 0 ≤ R → q₀ ≤ R^2/B →
      ‖A.cutoff j t R (V.vector k a x) - V.vector (k+1) (Fin.cons j a) (prepend i t x)‖ ≤
        Real.sqrt B * Real.exp (-(Real.log 2/2) * Real.exp (R^2/(16*B)))

theorem Insertion.angular_estimate (A : Insertion V) (hd : ChartDensity M K)
    (hm : RepresentsMoments μ M) (hg : JointInsertionChainBound μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (r : ℝ), 0 < r →
      ∃ L q₀ : ℝ, 0 ≤ L ∧ 0 < q₀ ∧ ∀ t : ℝ, 0 < t →
        ∃ B : ℝ, 1 ≤ B ∧ B ≤ C * (1+t⁻¹^3) ∧ AngularEstimate A k r L q₀ t B := by
  obtain ⟨C,D,hC,hg⟩ := V.angular_growth hd hm hg
  refine ⟨C,hC,fun k r hr => ?_⟩
  obtain ⟨q₀,hq₀,htail⟩ := insertionSpectralCutoff_tail (D k r) k
  let L := D k r * (1+1)^(2*k) * Real.log (Real.exp 1 + 1)
  refine ⟨Real.sqrt L,q₀,Real.sqrt_nonneg _,hq₀,fun t ht => ?_⟩
  obtain ⟨B,hB,hsize,hb⟩ := hg t ht
  refine ⟨B,hB,hsize,?_⟩
  intro j a x hpos hx hd
  let u : Start N i := ⟨k,a,x,hpos⟩
  have hB₀ := zero_lt_one.trans_le hB
  have hu := hb j u r hr hx hd
  constructor
  · have he : ‖V.chain j t u 1‖^2 ≤ L * B := by
      apply (hu 1).trans_eq
      change D k r * (1+((1:ℕ):ℝ))^(2*k) *
        (B * Real.log (Real.exp 1 + ((1:ℕ):ℝ)))^1 = L * B
      rw [Nat.cast_one,pow_one]
      unfold L
      ring
    rw [← Real.sqrt_mul' _ hB₀.le]
    rw [V.chain_one] at he
    exact Real.le_sqrt_of_sq_le he
  · intro R hR hq
    have he := htail _ (A.selfAdjoint j t ht) (V.chain j t u)
      (A.acts j t ht u) B R hB₀ hR hq hu
    rw [V.chain_zero,V.chain_one] at he
    rw [A.cutoff_eq j ht,norm_sub_rev]
    exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
