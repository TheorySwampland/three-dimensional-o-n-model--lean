module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Independent private readings may first be averaged on their own
spin boxes. The simultaneous cut and the reverse free-box inequality
then give a bound uniform in both the number and sizes of boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Critical Filter NonGaussian Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Compact (ApartAt ProductControl productControl)
open Real (exp)
open QFTInfra.Foundation

local notation "Σ₂" => SpinConfiguration 2

variable {T Ω : Type} [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Σ₂} {μ : Measure Ω} {I : Finset T} {g : T → Ω → ℝ}

/-- A representation after integrating local private marks. Each test
is recentered at its own origin. -/
structure LocalProduct (ν : ProbabilityMeasure Σ₂) (r₀ : ℕ)
    (μ : Measure Ω) (I : Finset T) (g : T → Ω → ℝ) where
  x : Fin I.card → Site
  radius : Fin I.card → ℕ
  tests : Fin I.card → Observable
  ample : ∀ i, r₀ ≤ radius i
  apart : ApartAt x radius
  bounded : ∀ i, Bounded (tests i)
  localize : ∀ i, DependsOn (tests i) (box (radius i) : Set Site)
  one : ∀ i, ∃ j ∈ I, (∫ σ, tests i σ ∂ν.toMeasure) = ∫ ω, g j ω ∂μ
  all : moment μ g I = Transfer.productWord ν tests x

theorem local_product (hν : IsFreeBoundaryState betaChi ν) :
    ∃ r₀ : ℕ, ∃ γ c C : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < c ∧ 0 < C ∧
    ∀ {T Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {I : Finset T} {g : T → Ω → ℝ}
      {H : ℝ}, 0 ≤ H → LocalProduct ν r₀ μ I g →
        (∀ i ∈ I, (∫ x, g i x ∂μ) ≤ exp (-H)) →
          moment μ g I ≤ (C * exp (-(c * H^γ))) ^ I.card := by
  obtain ⟨γ,c,C,hγ,hγ',hc,hC,hr⟩ := reverseMoment_of_twist hν Current.bounded_twist
  obtain ⟨D,hD,hp⟩ := productControl hν Current.bounded_twist
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and hr)
  refine ⟨r₀,γ,c,D*C,hγ,hγ',hc,mul_pos hD hC,?_⟩
  intro T Ω _ μ I g H hH u hg
  have ha i := (hr₀ (u.radius i) (u.ample i)).1
  have hb (i) : IsBoundedObservable (u.tests i) := by
    refine ⟨(u.bounded i).measurable,1,fun σ => ?_⟩
    rw [abs_of_nonneg ((u.bounded i).lower σ)]
    exact (u.bounded i).upper σ
  have he (i) : prediction (u.tests i) (u.radius i) ≤ C * exp (-(c * H^γ)) := by
    obtain ⟨j,hj,he⟩ := u.one i
    have h := u.bounded i
    refine (prediction_le_integral (by have := ha i; omega) h.measurable
      (h.integrable _)).trans ?_
    simp only [abs_of_nonneg (h.lower _)]
    exact (hr₀ _ (u.ample i)).2 _ h.measurable (u.localize i)
      (fun σ => ⟨h.lower σ,h.upper σ⟩) H hH (he.trans_le (hg j hj))
  rw [u.all,mul_assoc D,mul_pow]
  refine (le_abs_self _).trans ((hp ha u.apart hb u.localize).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD.le _)
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := univ) (fun i _ => prediction_nonneg (u.tests i) (u.radius i)) (fun i _ => he i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
