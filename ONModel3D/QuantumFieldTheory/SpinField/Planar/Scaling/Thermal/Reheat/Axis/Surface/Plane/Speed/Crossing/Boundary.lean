module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Clock

/-! Compare the physical and ambient orders. Equality on their shared
boundary gives exact commutation by dense heat cancellation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra
open Light.Plane (Framed)

open Complex
open scoped ComplexConjugate

variable {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  (b : ℕ → Band) (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)

theorem plus_heat {s : ℝ} {z : ℂ} (hz : 0 < z.re) (hs : z.re < s)
    {P Q : Patch} {X Y : operators Light.Wave.Layer}
    (hP : Framed V t P) (hQ : Framed V t Q) (hX : Light.Wave.On V P X) (hY : Light.Wave.On V Q Y)
    (x y : Hilbert b hV ht) :
    plus b hV ht s (observe b hV ht X) (observe b hV ht Y) x y z =
      inner ℂ (realize b hV ht x)
        ((clock b t).evolution V (((s : ℂ)-z)*I)
          (operator V X ((clock b t).evolution V (z*I)
            (operator V Y ((clock b t).evolution V ((s : ℂ)*I) (realize b hV ht y)))))) := by
  have hs₀ : 0 ≤ ((s : ℂ)*I).im := by simpa using (hz.trans hs).le
  have hz₁ : 0 < (z*I).im := by simpa using hz
  have hz₂ : 0 < (((s : ℂ)-z)*I).im := by simpa using sub_pos.mpr hs
  unfold plus
  rw [← (realize b hV ht).inner_map_map x,
    heat_observe b hV ht hP hX hz₂,
    heat_observe b hV ht hQ hY hz₁,
    realize_time b hV ht hs₀]

theorem minus_heat {s : ℝ} {z : ℂ} (hz : 0 < z.re) (hs : z.re < s)
    {P Q : Patch} {X Y : operators Light.Wave.Layer}
    (hP : Framed V t P) (hQ : Framed V t Q) (hX : Light.Wave.On V P X) (hY : Light.Wave.On V Q Y)
    (x y : Hilbert b hV ht) :
    minus b hV ht s (observe b hV ht X) (observe b hV ht Y) x y (-z) =
      inner ℂ (realize b hV ht x)
        ((clock b t).evolution V ((s : ℂ)*I)
          (operator V Y ((clock b t).evolution V (z*I)
            (operator V X ((clock b t).evolution V (((s : ℂ)-z)*I) (realize b hV ht y)))))) := by
  have hs₀ : 0 < ((s : ℂ)*I).im := by simpa using hz.trans hs
  have hz₁ : 0 < (z*I).im := by simpa using hz
  have hz₂ : 0 ≤ (((s : ℂ)-z)*I).im := by simpa using sub_nonneg.mpr hs.le
  unfold minus
  rw [neg_neg,← sub_eq_add_neg,← (realize b hV ht).inner_map_map x,
    heat_observe b hV ht hQ hY hs₀,
    heat_observe b hV ht hP hX hz₁,
    realize_time b hV ht hz₂]

theorem commute_of_boundary {s : ℝ} (hs : 0 < s)
    (X Y : Hilbert b hV ht →L[ℂ] Hilbert b hV ht) (u : ℝ)
    (h : ∀ x y, plus b hV ht s X Y x y ((u : ℂ)*I) = minus b hV ht s X Y x y ((u : ℂ)*I)) :
    Commute (time b hV ht u * X * time b hV ht (-(u : ℂ))) Y := by
  let T := time b hV ht
  let H := T ((s : ℂ)*I)
  let A := T u * X * T (-(u : ℂ))
  have hIm : 0 ≤ ((s : ℂ)*I).im := by simpa using hs.le
  have hR : 0 ≤ (u : ℂ).im := by simp
  have hR' : 0 ≤ (-(u : ℂ)).im := by simp
  have hmid : (u : ℂ)*I*I = -(u : ℂ) := by rw [mul_assoc,I_mul_I,mul_neg,mul_one]
  have hmid' : (-((u : ℂ)*I))*I = (u : ℂ) := by rw [neg_mul,hmid,neg_neg]
  have hhead : T (((s : ℂ)-(u : ℂ)*I)*I) = H * T u := by
    rw [sub_mul,hmid,sub_neg_eq_add]
    exact time_add b hV ht hIm hR
  have htail : T (((s : ℂ)+(u : ℂ)*I)*I) = T (-(u : ℂ)) * H := by
    rw [add_mul,hmid,add_comm]
    exact time_add b hV ht hR' hIm
  have he (x y : Hilbert b hV ht) :
      inner ℂ x (H ((A*Y) (H y))) = inner ℂ x (H ((Y*A) (H y))) := by
    have hc := h x y
    change inner ℂ x (T (((s : ℂ)-(u : ℂ)*I)*I) (X (T ((u : ℂ)*I*I) (Y (H y))))) =
      inner ℂ x (H (Y (T ((-((u : ℂ)*I))*I) (X (T (((s : ℂ)+(u : ℂ)*I)*I) y))))) at hc
    rw [hhead,hmid,hmid',htail] at hc
    exact hc
  have hself : H.adjoint = H := by
    simpa only [H,T,map_mul,conj_ofReal,conj_I,mul_neg,neg_neg,ContinuousLinearMap.star_eq_adjoint]
      using (time_star b hV ht hIm).symm
  have hd : DenseRange H := time_dense b hV ht hs
  have he' (y : Hilbert b hV ht) : (A*Y) (H y) = (Y*A) (H y) := by
    apply hd.eq_of_inner_right ℂ
    intro x
    simpa only [← ContinuousLinearMap.adjoint_inner_left H,hself] using he x y
  show A*Y = Y*A
  apply ContinuousLinearMap.ext
  intro y
  exact hd.induction_on y (isClosed_eq (A*Y).continuous (Y*A).continuous) he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing
end
