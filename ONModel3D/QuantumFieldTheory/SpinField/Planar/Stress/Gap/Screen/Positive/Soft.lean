module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Bound

/-! The three tilted partition functions agree with the soft annulus pins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {R : ℕ}

theorem star_field (Ω S : Finset Site) (t : ℝ) :
    Twist.star (region Ω S) id t 1 =
      Pressure.field (Ω := Ω) (fun x => if x ∈ S then t else 0) := by
  funext z
  simp only [Twist.star, Pi.one_apply, div_one, Pressure.field, region, Finset.sum_filter,
    Finset.mul_sum, mul_ite, ite_mul, zero_mul, mul_zero]

theorem weight_add {Ω : Finset Site} (F : (↥Ω → Circle) → ℝ) (a b : Site → ℝ) :
    Dose.weight F (a+b) = Dose.weight F a * Pressure.field b := by
  funext z
  simp only [Dose.weight, Pressure.field, Pi.add_apply, Pi.mul_apply,
    add_mul, Finset.sum_add_distrib, Real.exp_add, mul_assoc]

theorem soft_inner (o : ↥(Pressure.volume R)) (w : Site → ℝ) (t : ℝ) :
    Pressure.soft (Pressure.source o w) (region (Pressure.volume R) (Pressure.inner R)) t =
      Dose.Z (W o) (w + u R t) := by
  rw [Pressure.soft, star_field, Dose.Z, weight_add]
  rfl

theorem soft_seam (o : ↥(Pressure.volume R)) (w : Site → ℝ) (t : ℝ) :
    Pressure.soft (Pressure.source o w) (region (Pressure.volume R) (Pressure.seam R)) t =
      Dose.Z (W o) (w + v R t) := by
  rw [Pressure.soft, star_field, Dose.Z, weight_add]
  rfl

theorem soft_both (o : ↥(Pressure.volume R)) (hR : 0 < R) (w : Site → ℝ) (t : ℝ) :
    Pressure.soft (Pressure.source o w)
      (region (Pressure.volume R) (Pressure.inner R) ∪ region (Pressure.volume R) (Pressure.seam R)) t =
      Dose.Z (W o) (w + v R t + u R t) := by
  have he : (fun x => if x ∈ Pressure.inner R ∪ Pressure.seam R then t else 0) =
      v R t + u R t := by
    funext x
    by_cases hx : x ∈ Pressure.inner R
    · have hy := Finset.disjoint_left.mp (Pressure.inner_disjoint hR) hx
      simp [u, v, hx, hy]
    simp [u, v, hx]
  rw [Pressure.soft, ← region_union, star_field, he, Dose.Z, add_assoc, weight_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive
end
