module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Tilt
import Mathlib.Tactic.Ring

/-! Exchange an inner set of private atoms together with the spin
region. The ratio of the ordered rows cancels site by site, while
the tilt is checked only on the table that actually bears it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Frontier (Ordered)
open scoped Classical ENNReal

variable {Λ S : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {R : Finset I} {K : Ordered I A (Pattern 2 Λ)}
    {D F : Evidence (∀ i, A i)} {x y u v : Draw Λ (∀ i, A i)}

namespace Exchange


def splice (S : Finset Site) (R : Finset I) (u v : Draw Λ (∀ i, A i)) : Draw Λ (∀ i, A i) :=
  ((pin (Λ \ S) u v).1,patch R u.2 v.2)

def block (S : Finset Site) (R : Finset I) : Exchange Λ (∀ i, A i) :=
  region S (couple R) (twice R)

omit [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
theorem spin (i : ↥Λ) :
    (splice S R u v).1 i = if i.val ∈ S then v.1 i else u.1 i := by
  by_cases hi : i.val ∈ S <;> simp [splice,pin,hi]

omit [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
theorem Aligned.keep (h : Aligned D F x y S) (hu : D.same x u) (hv : F.same y v)
    (he : D.code x.2 (patch R u.2 v.2)) : D.same x (splice S R u v) := by
  refine ⟨fun i hi => ?_,he⟩
  rw [spin]
  by_cases hs : i.val ∈ S
  · rw [ite_eq_left hs]
    exact (h.fixed i hs hi).trans (hv.1 i ((h.pins i hs).mp hi))
  rw [ite_eq_right hs]
  exact hu.1 i hi

def Rows (K : Ordered I A (Pattern 2 Λ)) (S : Finset Site) (R : Finset I)
    (u v : Draw Λ (∀ i, A i)) : Prop :=
  ∀ i, K.kernel i (splice S R u v).1 (splice S R u v).2 =
    K.kernel i (if i ∈ R then v else u).1 (if i ∈ R then v else u).2

omit [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
theorem row_product (h : Rows K S R u v) (g : Rows K S R v u) :
    (K.law (splice S R u v).1).mass (splice S R u v).2 *
      (K.law (splice S R v u).1).mass (splice S R v u).2 =
    (K.law u.1).mass u.2 * (K.law v.1).mass v.2 := by
  simp only [Ordered.law,Ordered.mass]
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [h i,g i]
  by_cases hi : i ∈ R <;> simp [splice,patch,hi,mul_comm]

theorem Collar.product (hc : Collar D F x y S) (hν : IsFreeBoundaryState betaChi ν)
    (hu : D.same x u) (hv : F.same y v)
    (h : Rows K S R u v) (g : Rows K S R v u) :
    density ν K.law (splice S R u v) * density ν K.law (splice S R v u) =
      density ν K.law u * density ν K.law v := by
  have he : windowDensity 2 Λ (betaChi,ν) (splice S R u v).1 *
      windowDensity 2 Λ (betaChi,ν) (splice S R v u).1 =
      windowDensity 2 Λ (betaChi,ν) u.1 * windowDensity 2 Λ (betaChi,ν) v.1 :=
    hc.preserve (hk := twice R) hν hu hv
  unfold density
  rw [mul_mul_mul_comm,he,row_product h g,mul_mul_mul_comm]

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
