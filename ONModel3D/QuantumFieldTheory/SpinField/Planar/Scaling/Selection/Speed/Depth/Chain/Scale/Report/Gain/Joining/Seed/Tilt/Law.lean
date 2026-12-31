module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Product
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Condition the microscopic tilt on one report word. Its local
factor cancels from the posterior, leaving a bounded exterior density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

open Real (exp)
open Angle (Exterior)

/-- G includes the overall normalizing constant. It is fixed throughout
the record box. The dependence of the local weight on the report is W. -/
structure Law (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L) (R : ℕ)
    (q W : Word A R → ℝ) (G : Ω → ℝ) : Prop where
  positive : ∀ x, 0 < q x
  nonneg : ∀ σ, 0 ≤ G σ
  bounded : IsBoundedObservable G
  mass : ∀ x, q x = ∫ σ, G σ * exp (W x) * P.weight x σ ∂ν.toMeasure

namespace Law

variable {q W : Word A R → ℝ} {G : Ω → ℝ} (h : Law ν P R q W G)

def density (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L) (q W : Word A R → ℝ)
    (G : Ω → ℝ) (x : Word A R) (σ : Ω) :=
  (P.mass ν x / q x * exp (W x)) * G σ

include h

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem bound (x : Word A R) : IsBoundedObservable (density ν P q W G x) :=
  h.bounded.smul _

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem lower (x : Word A R) (σ : Ω) : 0 ≤ density ν P q W G x σ :=
  mul_nonneg (mul_nonneg (div_nonneg (P.mass_pos ..).le (h.positive x).le)
    (Real.exp_pos _).le) (h.nonneg _)

theorem joint (x : Word A R) (F : Ω → ℝ) :
    q x * (∫ σ, density ν P q W G x σ * F σ ∂P.posterior ν R x) =
      ∫ σ, G σ * exp (W x) * P.weight x σ * F σ ∂ν.toMeasure := by
  have he (σ : Ω) : q x * (density ν P q W G x σ * F σ) =
      P.mass ν x * (G σ * exp (W x) * F σ) := by
    unfold density
    calc
      _ = (q x * (P.mass ν x / q x)) * (G σ * exp (W x) * F σ) := by ring
      _ = _ := by rw [mul_div_cancel₀ _ (h.positive x).ne']
  rw [← integral_const_mul]
  simp_rw [he]
  rw [integral_const_mul,P.posterior_mean]
  exact integral_congr_ae (.of_forall fun σ => by dsimp only; ring)

def post (x : Word A R) : ProbabilityMeasure Ω := by
  refine ⟨(P.posterior ν R x).withDensity (fun σ => ENNReal.ofReal (density ν P q W G x σ)),⟨?_⟩⟩
  have he := h.joint x (fun _ => 1)
  simp only [mul_one,← h.mass] at he
  have hn := mul_left_cancel₀ (h.positive x).ne' (he.trans (mul_one _).symm)
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (Reflect.Trial.integrable_observable (h.bound x) _) (.of_forall (h.lower x)),hn,ENNReal.ofReal_one]

theorem post_integral (x : Word A R) (F : Ω → ℝ) :
    (∫ σ, F σ ∂(h.post x).toMeasure) =
    ∫ σ, density ν P q W G x σ * F σ ∂P.posterior ν R x := by
  change (∫ σ, F σ ∂(P.posterior ν R x).withDensity
    (fun σ => ENNReal.ofReal (density ν P q W G x σ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (h.bound x).1.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (h.lower x σ)])

def exterior (ho : ∀ σ τ, (∀ w, index 0 L w ∉ box u → σ w = τ w) → G σ = G τ) :
    Exterior ν P R u where
  post := h.post
  density := density ν P q W G
  bound := h.bound
  outside _ _ _ hs := congrArg (_ * ·) (ho _ _ hs)
  law := h.post_integral

theorem weighted (ho : ∀ σ τ, (∀ w, index 0 L w ∉ box u → σ w = τ w) → G σ = G τ) :
    (h.exterior ho).Weighted q W := by
  refine ⟨G,fun x F => ?_⟩
  exact (congrArg (q x * ·) (h.post_integral x F)).trans (h.joint x F)

end Law
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt
end
