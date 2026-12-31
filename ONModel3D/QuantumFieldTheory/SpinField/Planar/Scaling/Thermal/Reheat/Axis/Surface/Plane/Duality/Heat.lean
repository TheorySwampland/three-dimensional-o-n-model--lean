module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Whole

/-! Move one framed observation through positive heat on either
side. The second observation may occupy the full exterior. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Complex Ultra
open Light.Plane (Framed)
open Light.Recover (dagger on_adjoint)
open Lower.Crossing (Passage rawPlus rawMinus)
open scoped ComplexConjugate

variable (χ : ℕ → Band) {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop)

private theorem adjoint_time {z : ℂ} (hz : 0 ≤ z.im) (x : Hilbert χ hV ht) :
    ((clock χ t).evolution V z).adjoint (realize χ hV ht x) =
      realize χ hV ht ((time χ hV ht z).adjoint x) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    ← (clock χ t).evolution_star V hz, ← time_star χ hV ht hz]
  exact (realize_time χ hV ht (z := -star z) (by simpa using hz) x).symm

private theorem adjoint_heat {z : ℂ} (hz : 0 < z.im) {P : Patch}
    {X : operators Light.Wave.Layer} (hP : Framed V t P) (hX : Light.Wave.On V P X)
    (x : Hilbert χ hV ht) :
    ((clock χ t).evolution V z).adjoint ((operator V X).adjoint (realize χ hV ht x)) =
      realize χ hV ht ((time χ hV ht z).adjoint ((observe χ hV ht X).adjoint x)) := by
  have hD : operator V (dagger X) = star (operator V X) :=
    operator_adjoint V (.of_forall fun _ => rfl)
  simp only [← ContinuousLinearMap.star_eq_adjoint, ← hD, star_observe χ hV ht X,
    ← (clock χ t).evolution_star V hz.le, ← time_star χ hV ht hz.le]
  exact (heat_observe χ hV ht hP (on_adjoint hX) (z := -star z) (by simpa using hz) x).symm

theorem plus_heat {s : ℝ} {z : ℂ} (hz : 0 < z.re) (hs : z.re < s)
    {P : Patch} {X Y : operators Light.Wave.Layer} (hP : Framed V t P) (hX : Light.Wave.On V P X)
    (x y : Hilbert χ hV ht) :
    Speed.Crossing.plus χ hV ht s (observe χ hV ht X) (observe χ hV ht Y) x y z =
      inner ℂ (realize χ hV ht x)
        ((clock χ t).evolution V (((s : ℂ)-z)*I)
          (operator V X ((clock χ t).evolution V (z*I)
            (operator V Y ((clock χ t).evolution V ((s : ℂ)*I) (realize χ hV ht y)))))) := by
  have hs₀ : 0 ≤ ((s : ℂ)*I).im := by simpa using (hz.trans hs).le
  have hz₁ : 0 < (z*I).im := by simpa using hz
  have hz₂ : 0 ≤ (((s : ℂ)-z)*I).im := by simpa using sub_nonneg.mpr hs.le
  unfold Speed.Crossing.plus
  rw [← ContinuousLinearMap.adjoint_inner_left (time χ hV ht (((s : ℂ)-z)*I)),
    ← ContinuousLinearMap.adjoint_inner_left (observe χ hV ht X),
    ← ContinuousLinearMap.adjoint_inner_left (time χ hV ht (z*I)),
    observe_inner χ hV ht Y,
    ← ContinuousLinearMap.adjoint_inner_left ((clock χ t).evolution V (((s : ℂ)-z)*I)),
    ← ContinuousLinearMap.adjoint_inner_left (operator V X),
    ← ContinuousLinearMap.adjoint_inner_left ((clock χ t).evolution V (z*I)),
    adjoint_time χ hV ht hz₂, adjoint_heat χ hV ht hz₁ hP hX, realize_time χ hV ht hs₀]

theorem minus_heat {s : ℝ} {z : ℂ} (hz : 0 < z.re) (hs : z.re < s)
    {P : Patch} {X Y : operators Light.Wave.Layer} (hP : Framed V t P) (hX : Light.Wave.On V P X)
    (x y : Hilbert χ hV ht) :
    Speed.Crossing.minus χ hV ht s (observe χ hV ht X) (observe χ hV ht Y) x y (-z) =
      inner ℂ (realize χ hV ht x)
        ((clock χ t).evolution V ((s : ℂ)*I)
          (operator V Y ((clock χ t).evolution V (z*I)
            (operator V X ((clock χ t).evolution V (((s : ℂ)-z)*I) (realize χ hV ht y)))))) := by
  have hs₀ : 0 ≤ ((s : ℂ)*I).im := by simpa using (hz.trans hs).le
  have hz₁ : 0 < (z*I).im := by simpa using hz
  have hz₂ : 0 ≤ (((s : ℂ)-z)*I).im := by simpa using sub_nonneg.mpr hs.le
  unfold Speed.Crossing.minus
  rw [neg_neg, ← sub_eq_add_neg,
    ← ContinuousLinearMap.adjoint_inner_left (time χ hV ht ((s : ℂ)*I)),
    observe_inner χ hV ht Y,
    ← ContinuousLinearMap.adjoint_inner_left ((clock χ t).evolution V ((s : ℂ)*I)),
    adjoint_time χ hV ht hs₀, ← realize_time χ hV ht hz₂,
    ← heat_observe χ hV ht hP hX hz₁]

variable {D : Flow Light.Wave.Layer}
    {P : Patch} {X Y : operators Light.Wave.Layer}

theorem commute_of_passage {s u : ℝ}
    (hheat : ∀ s : ℝ, 0 < s → D.evolution V ((s : ℂ)*I) = (clock χ t).evolution V ((s : ℂ)*I))
    (hs : 0 < s) (hP : Framed V t P) (hX : Light.Wave.On V P X)
    (h : ∀ x y : Hilbert χ hV ht, ∃ ξ η : sections Light.Wave.Layer,
      vector V ξ = realize χ hV ht x ∧ vector V η = realize χ hV ht y ∧
      Passage V s u (rawPlus D X Y ξ η s) (rawMinus D X Y ξ η s)) :
    Commute (time χ hV ht u * observe χ hV ht X * time χ hV ht (-(u : ℂ)))
      (observe χ hV ht Y) := by
  have he := Lower.Crossing.evolution_eq_of_heat D (clock χ t) V (Light.Recover.digits_atTop hV) hheat
  apply Speed.Crossing.commute_of_boundary χ hV ht hs
  intro x y
  obtain ⟨ξ, η, hξ, hη, hp⟩ := h x y
  refine hp.boundary ?_ ?_ (Speed.Crossing.plus_continuous χ hV ht _ _ _ _ _)
    (Speed.Crossing.minus_continuous χ hV ht _ _ _ _ _)
  · intro z hz hzs
    rw [plus_heat χ hV ht hz hzs hP hX x y, ← hξ, ← hη,
      ← he (((s : ℂ)-z)*I) (by simpa using sub_pos.mpr hzs), ← he (z*I) (by simpa),
      ← hheat s hs]
    exact Lower.Crossing.rawPlus_tendsto D V X Y ξ η hz.le hzs.le
  · intro z hz hzs
    rw [minus_heat χ hV ht hz hzs hP hX x y, ← hξ, ← hη,
      ← he (((s : ℂ)-z)*I) (by simpa using sub_pos.mpr hzs), ← he (z*I) (by simpa),
      ← hheat s hs]
    exact Lower.Crossing.rawMinus_tendsto D V X Y ξ η hz.le hzs.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
