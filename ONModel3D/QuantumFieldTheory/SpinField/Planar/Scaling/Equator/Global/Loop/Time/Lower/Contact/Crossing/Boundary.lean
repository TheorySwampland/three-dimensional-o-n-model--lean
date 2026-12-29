module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Crossing.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Heat

/-! Equality of the two boundary coefficients gives physical commutation by dense heat cancellation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Complex Filter MeasureTheory StatisticalMechanics
open Light (Index)
open Light.Plane (Hilbert time time_add time_star time_dense)
open NonGaussian (betaChi)
open scoped ComplexConjugate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
  {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
  (ht : Tendsto t U atTop)

theorem commute_of_boundary {s : ℝ} (hs : 0 < s)
    (X Y : Hilbert hν hV ht →L[ℂ] Hilbert hν hV ht) (u : ℝ)
    (h : ∀ x y, plus hν hV ht s X Y x y ((u : ℂ)*I) = minus hν hV ht s X Y x y ((u : ℂ)*I)) :
    Commute (time hν hV ht u * X * time hν hV ht (-(u : ℂ))) Y := by
  let T := time hν hV ht
  let H := T ((s : ℂ)*I)
  let A := T u * X * T (-(u : ℂ))
  have hIm : 0 ≤ ((s : ℂ)*I).im := by simpa using hs.le
  have hR : 0 ≤ (u : ℂ).im := by simp
  have hR' : 0 ≤ (-(u : ℂ)).im := by simp
  have hmid : (u : ℂ)*I*I = -(u : ℂ) := by rw [mul_assoc,I_mul_I,mul_neg,mul_one]
  have hmid' : (-((u : ℂ)*I))*I = (u : ℂ) := by rw [neg_mul,hmid,neg_neg]
  have hhead : T (((s : ℂ)-(u : ℂ)*I)*I) = H * T u := by
    rw [sub_mul,hmid,sub_neg_eq_add]
    exact time_add hν hV ht hIm hR
  have htail : T (((s : ℂ)+(u : ℂ)*I)*I) = T (-(u : ℂ)) * H := by
    rw [add_mul,hmid,add_comm]
    exact time_add hν hV ht hR' hIm
  have he (x y : Hilbert hν hV ht) :
      inner ℂ x (H ((A*Y) (H y))) = inner ℂ x (H ((Y*A) (H y))) := by
    have hc := h x y
    change inner ℂ x (T (((s : ℂ)-(u : ℂ)*I)*I) (X (T ((u : ℂ)*I*I) (Y (H y))))) =
      inner ℂ x (H (Y (T ((-((u : ℂ)*I))*I) (X (T (((s : ℂ)+(u : ℂ)*I)*I) y))))) at hc
    rw [hhead,hmid,hmid',htail] at hc
    exact hc
  have hself : H.adjoint = H := by
    simpa only [H,T,map_mul,conj_ofReal,conj_I,mul_neg,neg_neg,ContinuousLinearMap.star_eq_adjoint]
      using (time_star hν hV ht hIm).symm
  have hd : DenseRange H := time_dense hν hV ht hs
  have he' (y : Hilbert hν hV ht) : (A*Y) (H y) = (Y*A) (H y) := by
    apply hd.eq_of_inner_right ℂ
    intro x
    simpa only [← ContinuousLinearMap.adjoint_inner_left H,hself] using he x y
  show A*Y = Y*A
  apply ContinuousLinearMap.ext
  intro y
  exact hd.induction_on y (isClosed_eq (A*Y).continuous (Y*A).continuous) he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
