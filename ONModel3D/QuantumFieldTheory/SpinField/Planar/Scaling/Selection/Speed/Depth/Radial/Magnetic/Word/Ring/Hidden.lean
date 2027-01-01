module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Fill

/-! Use only the active annulus in the smallness hypothesis of the
physical separator. All exterior tests and both required powers
share the resulting exponential estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open MeasureTheory ProbabilityTheory Filter
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (outer extra glue extra_glue)
open scoped Classical ProbabilityTheory

variable {Ω U V A C : Type} [mΩ : MeasurableSpace Ω]
    [mU : MeasurableSpace U] [mV : MeasurableSpace V]
    [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {δ : ℝ}
    {x : Ω → U} {z : Ω → V} {R : Ω → C} {F : Ω → ℝ}
    {m n : ℕ} (e : C ≃ (↥(outer m n) → A))
    {p : Measure (Word A m)} [IsProbabilityMeasure p]

open Critical NonGaussian
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band (domain)
open Chain.Scale.Report.Gain.Carrier (annular)

def Hidden (ν : ProbabilityMeasure (SpinConfiguration 2))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R : Ω → C) (O : MeasurableSpace Ω)
    (F : Ω → ℝ) (m n : ℕ) (η : ℝ) :=
  let : MeasurableSpace Ω := mΩ
  ∃ (U V A : Type) (mU : MeasurableSpace U) (mV : MeasurableSpace V)
    (_ : StandardBorelSpace U) (_ : StandardBorelSpace V) (_ : Nonempty U) (_ : Nonempty V)
    (_ : Fintype A) (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
    (e : C ≃ (↥(outer m n) → A)) (p : Measure (Word A m)) (_ : IsProbabilityMeasure p)
    (x : Ω → U) (z : Ω → V)
    (T : Recovery.Letter.Model ν (μ.prod p) (x ∘ Prod.fst) (z ∘ Prod.fst) (complete e R) m 1),
    Measurable x ∧ Measurable z ∧ O = mV.comap z ∧ Measurable[mU.comap x] F ∧
    T.sensor.Small n (domain n \ box (m+3)) η

theorem annuli {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ η H c : ℝ, 0 < η ∧ 0 < H ∧ 0 < c ∧
    ∀ {Ω I : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {m n : ℕ} {C : I → Type} {R : ∀ i, Ω → C i}
      {O : I → MeasurableSpace Ω} {V : I → Ω → ℝ},
      (∀ i, Hidden ν μ (R i) (O i) (V i) m n η) →
      (∀ i, keys (R i) ≤ mΩ) → (∀ i, O i ≤ mΩ) →
      (∀ i, ∀ᵐ x ∂μ, |V i x| ≤ 1) →
      (∀ i j, j ≠ i → keys (R j) ≤ O i) →
      (∀ i j, j ≠ i → Measurable[O i] (V j)) → (∀ i, Measurable (V i)) →
      Meet.Marker.Ring μ (fun i => keys (R i)) O V 1
        (2*(H * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m))))) := by
  obtain ⟨η,H,c,hη,hH,hc,ha⟩ := annular hν ht
  refine ⟨η,H,c,hη,hH,hc,?_⟩
  intro Ω I mΩ μ _ m n C R O V h hi he hv hy ho hm
  refine shrink (by positivity) (fun i => ?_) hi he hv hy ho hm
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,e,p,_,x,z,T,hx,hz,hO,hF,hs⟩ := h i
  rw [hO]
  exact padded e hx hz (hi i) hF (ha T (hx.comp measurable_fst) (hz.comp measurable_fst)
    (complete_measurable e (hi i)) hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
