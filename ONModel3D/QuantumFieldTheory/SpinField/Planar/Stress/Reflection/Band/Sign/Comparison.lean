module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Amplitude

/-! # A two-color comparison with a retraction of the first color -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology unitInterval

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {D : Finset V} {π : V → V} {x y X Y : E → V} {J K L R : E → ℝ}
    {a b : V}

theorem first_ratio
    (hp : ∀ i, π (π i) = π i) (hJ : 0 ≤ J) (hK : J ≤ K)
    (he : ∀ u, bondStrength (π ∘ x) (π ∘ y) K (raised D u) =
      bondStrength x y K (raised D u)) :
    Monotone (fun u => signPartition (π ∘ x) (π ∘ y) K (raised D u) /
      signPartition x y J (raised D u)) := by
  let P := fun u => signPartition x y K (raised D u)
  let Q := fun u => signPartition (π ∘ x) (π ∘ y) K (raised D u)
  have hi : Monotone (fun u => Q u / P u) := by
    intro u v huv
    simp only [Q, P, signPartition, he]
    exact identify_partition_mono x y (bondStrength_nonneg _ _ (hJ.trans hK) _)
      (monotone_bondStrength _ _ (hJ.trans hK) (monotone_raised _ huv)) hp
  have ht := (enlarge_ratio x y hJ hK).comp (monotone_raised D)
  intro u v huv
  have ho (w) : Q w / P w * (P w / signPartition x y J (raised D w)) =
      Q w / signPartition x y J (raised D w) :=
    div_mul_div_cancel₀ (signPartition_pos x y K (raised D w)).ne'
  change Q u / signPartition x y J (raised D u) ≤ Q v / signPartition x y J (raised D v)
  rw [← ho u, ← ho v]
  exact mul_le_mul (hi huv) (ht huv)
    (div_pos (signPartition_pos _ _ _ _) (signPartition_pos _ _ _ _)).le
    (div_pos (signPartition_pos _ _ _ _) (signPartition_pos _ _ _ _)).le

theorem first_reading (hp : ∀ i, π (π i) = π i)
    (ha : π a = a) (hb : π b = b) (hJ : 0 ≤ J) (hK : J ≤ K)
    (he : ∀ u, bondStrength (π ∘ x) (π ∘ y) K (raised D u) =
      bondStrength x y K (raised D u)) (u : V → I) :
    signReading x y J ![a, b] (raised D u) ≤
      signReading (π ∘ x) (π ∘ y) K ![a, b] (raised D u) := by
  have hj := bondStrength_nonneg x y hJ (raised D u)
  have hk : bondStrength x y J (raised D u) ≤ bondStrength x y K (raised D u) :=
    fun e => mul_le_mul_of_nonneg_right (hK e)
      (mul_nonneg (radius_nonneg _ _) (radius_nonneg _ _))
  rw [signReading, signReading, he]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => radius_nonneg _ _)
  refine (sign_expectation_mono _ hj hk _).trans (identify_le x y (hj.trans hk) hp ?_)
  intro ω
  rw [sign_sites, sign_sites, Fin.prod_univ_two, Fin.prod_univ_two]
  simp [ha, hb]

/-- First and second color partitions, over complementary amplitudes. -/
def density (D : Finset V) (x y X Y : E → V) (J L : E → ℝ) (u : V → I) : ℝ :=
  signPartition x y J (raised D u) * signPartition X Y L (raised D (otherBlock u))

def PairBound (D : Finset V) (x y X Y : E → V) (J L : E → ℝ)
    (a b : V) (δ : ℝ) : Prop :=
  mean (fun u => density D x y X Y J L u * signReading x y J ![a, b] (raised D u)) ≤
    δ * mean (density D x y X Y J L)

theorem compare_retract (hp : ∀ i, π (π i) = π i) (ha : π a = a) (hb : π b = b)
    (hJ : 0 ≤ J) (hK : J ≤ K) (hR : 0 ≤ R) (hL : R ≤ L)
    (he : ∀ u, bondStrength (π ∘ x) (π ∘ y) K (raised D u) =
      bondStrength x y K (raised D u)) {δ : ℝ}
    (h : PairBound D (π ∘ x) (π ∘ y) X Y K R a b δ) : PairBound D x y X Y J L a b δ := by
  have h₁ := raised_block D (sign_block x y J hJ)
  have h₂ := raised_block D (sign_block X Y L (hR.trans hL))
  have h₃ := raised_block D (sign_block (π ∘ x) (π ∘ y) K (hJ.trans hK))
  have h₄ := raised_block D (sign_block X Y R hR)
  exact transfer (h₁.combine h₂) (h₃.combine h₄)
    (combine_ratio h₁ h₂ h₃ h₄ (first_ratio hp hJ hK he)
      ((enlarge_ratio X Y hR hL).comp (monotone_raised D)))
    ((continuous_signReading x y J ![a,b]).comp (continuous_raised D))
    ((continuous_signReading (π ∘ x) (π ∘ y) K ![a,b]).comp (continuous_raised D))
    ((monotone_signReading x y J hJ ![a,b]).comp (monotone_raised D))
    (first_reading hp ha hb hJ hK he) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign
end
