module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Null
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spin

/-!
# Linear combinations of point sources

The support radii are kept as witnesses. Linearity is imposed only
on the observables, which define the physical readings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace PointSource

variable {U V : PointSource n}

def add (U V : PointSource n) : PointSource n where
  X := U.X + V.X
  r j := max (U.r j) (V.r j)
  bounded j := (U.bounded j).add (V.bounded j)
  support j := by
    simpa only [one_smul] using! dependsOn_box_combination (U.support j) (V.support j) 1 1
  shrinks k := by
    filter_upwards [U.shrinks k, V.shrinks k] with j hj hk
    rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
    exact max_le hj hk

def smul (b : ℝ) (U : PointSource n) : PointSource n where
  X := b • U.X
  r := U.r
  bounded j := (U.bounded j).smul b
  support j := fun _ _ h => congrArg (b • ·) (U.support j h)
  shrinks := U.shrinks

theorem Degree.add (hu : U.Degree p) (hv : V.Degree p) : (U.add V).Degree p := by
  obtain ⟨C, hC, hc⟩ := hu
  obtain ⟨D, hD, hd⟩ := hv
  refine ⟨C+D, add_pos hC hD, ?_⟩
  filter_upwards [hc, hd] with u h₁ h₂
  filter_upwards [h₁, h₂] with j h₃ h₄
  rw [add_mul]
  exact (prediction_add_le (U.bounded j) (V.bounded j) _).trans (add_le_add h₃ h₄)

theorem Degree.smul (hu : U.Degree p) (b : ℝ) : (U.smul b).Degree p := by
  obtain ⟨C, hC, hc⟩ := hu
  refine ⟨|b| * C + 1, by positivity, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin] with u h h₀
  filter_upwards [h] with j hj
  change prediction (b • U.X j) _ ≤ _
  rw [prediction_smul, add_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg zero_le_one (Real.rpow_nonneg (le_of_lt h₀) _)))

theorem Singlet.add (hu : U.Singlet) (hv : V.Singlet) : (U.add V).Singlet := by
  intro j
  simpa only [one_smul] using! (hu j).combination (hv j) 1 1

theorem Singlet.smul (hu : U.Singlet) (b : ℝ) : (U.smul b).Singlet := by
  intro j
  simpa only [zero_smul, add_zero] using! (hu j).combination (hu j) b 0

theorem Invisible.add (hu : U.Invisible ν (magneticTests z))
    (hv : V.Invisible ν (magneticTests z)) : (U.add V).Invisible ν (magneticTests z) := by
  intro m d hd
  filter_upwards [hu m _ (half_pos hd), hv m _ (half_pos hd)] with j h₁ h₂ b hb k hk hk' F hF
  have hf : IsBoundedObservable F := by
    obtain ⟨_, _, l, y, _, rfl⟩ := hF
    exact spinWord_bounded _ _ l y
  have he : pairing ν ((U.add V).X j) F = pairing ν (U.X j) F + pairing ν (V.X j) F := by
    simp only [pairing, PointSource.add, Pi.add_apply, add_mul]
    exact integral_add (((U.bounded j).mul hf).integrable ν) (((V.bounded j).mul hf).integrable ν)
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (h₁ b hb k hk hk' F hF)
    (h₂ b hb k hk hk' F hF)).trans_eq (add_halves d))

theorem Invisible.smul (hu : U.Invisible ν Q) (b : ℝ) : (U.smul b).Invisible ν Q := by
  intro m d hd
  have hp : 0 < |b| + 1 := by positivity
  filter_upwards [hu m _ (div_pos hd hp)] with j hj
  exact (hj.smul b).mono le_rfl ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (div_pos hd hp).le).trans_eq (mul_div_cancel₀ _ hp.ne'))

theorem Null.add (hu : U.Null) (hv : V.Null) : (U.add V).Null := by
  intro u h
  have hl := (hu u h).add (hv u h)
  rw [add_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (.of_forall fun _ => prediction_nonneg ..)
    (.of_forall fun j => prediction_add_le (U.bounded j) (V.bounded j) _)

theorem Null.smul (hu : U.Null) (b : ℝ) : (U.smul b).Null := by
  intro u h
  have hl := (hu u h).const_mul |b|
  rw [mul_zero] at hl
  exact hl.congr fun j => (prediction_smul b _ _).symm

theorem degree_congr (he : U.X = V.X) : U.Degree p ↔ V.Degree p := by
  unfold Degree
  rw [he]

theorem null_congr (he : U.X = V.X) : U.Null ↔ V.Null := by
  unfold Null
  rw [he]

end PointSource

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
