module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Kelvin

/-! The fourth moment of a finite window polynomial is unchanged by
similarities and spherical inversion. Restoring the dimension-three
coefficient gives the exact fourth moment of each approximating field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} [Fintype ι] {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

namespace Table

variable {A : Table ι}

theorem expectation_map (hm : WardMoments μ) (T : RealTest → RealTest)
    (hl : ∀ i, SameLaw μ (A.term i).tests ((A.term i).map T).tests) :
    (∫ φ, (A.map T).value φ ∂μ.toMeasure) = ∫ φ, A.value φ ∂μ.toMeasure := by
  rw [expectation hm, expectation hm]
  exact Finset.sum_congr rfl fun i _ => congrArg (A.coeff i * ·) (hl i).mixedMoment_eq.symm

theorem expectation_place (hm : WardMoments μ) (hc : ConformalLaw μ Δ) (ha : A.compact)
    (r : Spacing) (x : Point 2) :
    (∫ φ, (A.place Δ r x).value φ ∂μ.toMeasure) = ∫ φ, A.value φ ∂μ.toMeasure :=
  expectation_map hm _ fun i => Block.place_law hc (ha i) r x

theorem expectation_invert (hm : WardMoments μ) (hc : ConformalLaw μ Δ) (ha : A.good) :
    (∫ φ, (A.invert Δ).value φ ∂μ.toMeasure) = ∫ φ, A.value φ ∂μ.toMeasure :=
  expectation_map hm _ fun i => Block.invert_law hc (ha i)

theorem fourth_place (hm : WardMoments μ) (hc : ConformalLaw μ Δ) (ha : A.compact)
    (r : Spacing) (x : Point 2) :
    fourth μ (A.place Δ r x) = fourth μ A := by
  rw [fourth_join, fourth_join, place, ← map_join, ← map_join]
  exact expectation_place hm hc ((ha.join ha).join (ha.join ha)) r x

theorem fourth_invert (hm : WardMoments μ) (hc : ConformalLaw μ Δ) (ha : A.good) :
    fourth μ (A.invert Δ) = fourth μ A := by
  rw [fourth_join, fourth_join, invert, ← map_join, ← map_join]
  exact expectation_invert hm hc ((ha.join ha).join (ha.join ha))

def approx (A : Table ι) (Δ : ℝ) (r : Spacing) (x : Point 2) : Table ι :=
  (A.place Δ r x).mul (r.val ^ (-3 : ℝ))

theorem fourth_approx (hm : WardMoments μ) (hc : ConformalLaw μ Δ)
    (ha : A.compact) (r : Spacing) (x : Point 2) :
    fourth μ (A.approx Δ r x) = r.val ^ (-12 : ℝ) * fourth μ A := by
  rw [approx, fourth_mul, fourth_place hm hc ha, ← Real.rpow_mul_natCast r.property.le]
  norm_num

/-- Real fourth-moment norm. -/
def normFour (μ : FieldLaw 2) (A : Table ι) : ℝ :=
  Real.sqrt (Real.sqrt (fourth μ A))

theorem normFour_nonneg (μ : FieldLaw 2) (A : Table ι) :
    0 ≤ normFour μ A := Real.sqrt_nonneg _

theorem normFour_sq (μ : FieldLaw 2) (A : Table ι) :
    normFour μ A ^ 2 = Real.sqrt (fourth μ A) := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem normFour_place (hm : WardMoments μ) (hc : ConformalLaw μ Δ) (ha : A.compact)
    (r : Spacing) (x : Point 2) : normFour μ (A.place Δ r x) = normFour μ A := by
  rw [normFour, fourth_place hm hc ha, normFour]

theorem normFour_invert (hm : WardMoments μ) (hc : ConformalLaw μ Δ) (ha : A.good) :
    normFour μ (A.invert Δ) = normFour μ A := by
  rw [normFour, fourth_invert hm hc ha, normFour]

theorem normFour_approx (hm : WardMoments μ) (hc : ConformalLaw μ Δ)
    (ha : A.compact) (r : Spacing) (x : Point 2) :
    normFour μ (A.approx Δ r x) = r.val ^ (-3 : ℝ) * normFour μ A := by
  rw [normFour, approx, fourth_mul, fourth_place hm hc ha,
    show (4:ℕ) = 2*2 by norm_num, pow_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.rpow_nonneg r.property.le _)]
  rfl

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
