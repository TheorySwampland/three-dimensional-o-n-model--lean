module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Crossing.Heat

/-! Ordered heat coefficients with an arbitrary ambient second reading. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Complex Filter MeasureTheory StatisticalMechanics
open Light (Index Patch)
open Light.Plane (Hilbert time clock Framed observe realize observe_inner realize_time time_star star_observe)
open Light.Ultra
open Light.Recover (dagger on_adjoint)
open NonGaussian (betaChi)
open scoped ComplexConjugate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop)

private theorem adjoint_time {z : ℂ} (hz : 0 ≤ z.im) (x : Hilbert hν hV ht) :
    ((clock hν t).evolution V z).adjoint (realize hν hV ht x) =
      realize hν hV ht ((time hν hV ht z).adjoint x) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    ← (clock hν t).evolution_star V hz, ← time_star hν hV ht hz]
  exact realize_time hν hV ht (by simpa using hz) x

private theorem adjoint_heat {z : ℂ} (hz : 0 < z.im) {P : Patch}
    {X : operators Light.Wave.Layer} (hP : Framed V t P) (hX : Light.Wave.On V P X)
    (x : Hilbert hν hV ht) :
    ((clock hν t).evolution V z).adjoint ((operator V X).adjoint (realize hν hV ht x)) =
      realize hν hV ht ((time hν hV ht z).adjoint ((observe hν hV ht X).adjoint x)) := by
  have hD : operator V (dagger X) = star (operator V X) :=
    operator_adjoint V (.of_forall fun _ => rfl)
  simp only [← ContinuousLinearMap.star_eq_adjoint, ← hD, star_observe hν hV ht X,
    ← (clock hν t).evolution_star V hz.le, ← time_star hν hV ht hz.le]
  exact Crossing.observe_complex_heat hν hV ht (by simpa using hz) hP (on_adjoint hX) x

theorem plus_heat {s : ℝ} {z : ℂ} (hz : 0 < z.re) (hs : z.re < s)
    {P : Patch} {X Y : operators Light.Wave.Layer} (hP : Framed V t P) (hX : Light.Wave.On V P X)
    (x y : Hilbert hν hV ht) :
    Crossing.plus hν hV ht s (observe hν hV ht X) (observe hν hV ht Y) x y z =
      inner ℂ (realize hν hV ht x)
        ((clock hν t).evolution V (((s : ℂ)-z)*I)
          (operator V X ((clock hν t).evolution V (z*I)
            (operator V Y ((clock hν t).evolution V ((s : ℂ)*I) (realize hν hV ht y)))))) := by
  have hs₀ : 0 ≤ ((s : ℂ)*I).im := by simpa using (hz.trans hs).le
  have hz₁ : 0 < (z*I).im := by simpa using hz
  have hz₂ : 0 ≤ (((s : ℂ)-z)*I).im := by simpa using sub_nonneg.mpr hs.le
  unfold Crossing.plus
  rw [← ContinuousLinearMap.adjoint_inner_left (time hν hV ht (((s : ℂ)-z)*I)),
    ← ContinuousLinearMap.adjoint_inner_left (observe hν hV ht X),
    ← ContinuousLinearMap.adjoint_inner_left (time hν hV ht (z*I)),
    observe_inner hν hV ht Y,
    ← ContinuousLinearMap.adjoint_inner_left ((clock hν t).evolution V (((s : ℂ)-z)*I)),
    ← ContinuousLinearMap.adjoint_inner_left (operator V X),
    ← ContinuousLinearMap.adjoint_inner_left ((clock hν t).evolution V (z*I)),
    adjoint_time hν hV ht hz₂, adjoint_heat hν hV ht hz₁ hP hX, realize_time hν hV ht hs₀]

theorem minus_heat {s : ℝ} {z : ℂ} (hz : 0 < z.re) (hs : z.re < s)
    {P : Patch} {X Y : operators Light.Wave.Layer} (hP : Framed V t P) (hX : Light.Wave.On V P X)
    (x y : Hilbert hν hV ht) :
    Crossing.minus hν hV ht s (observe hν hV ht X) (observe hν hV ht Y) x y (-z) =
      inner ℂ (realize hν hV ht x)
        ((clock hν t).evolution V ((s : ℂ)*I)
          (operator V Y ((clock hν t).evolution V (z*I)
            (operator V X ((clock hν t).evolution V (((s : ℂ)-z)*I) (realize hν hV ht y)))))) := by
  have hs₀ : 0 ≤ ((s : ℂ)*I).im := by simpa using (hz.trans hs).le
  have hz₁ : 0 < (z*I).im := by simpa using hz
  have hz₂ : 0 ≤ (((s : ℂ)-z)*I).im := by simpa using sub_nonneg.mpr hs.le
  unfold Crossing.minus
  rw [neg_neg, ← sub_eq_add_neg,
    ← ContinuousLinearMap.adjoint_inner_left (time hν hV ht ((s : ℂ)*I)),
    observe_inner hν hV ht Y,
    ← ContinuousLinearMap.adjoint_inner_left ((clock hν t).evolution V ((s : ℂ)*I)),
    adjoint_time hν hV ht hs₀, realize_time hν hV ht hz₂,
    Crossing.observe_complex_heat hν hV ht hz₁ hP hX]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
