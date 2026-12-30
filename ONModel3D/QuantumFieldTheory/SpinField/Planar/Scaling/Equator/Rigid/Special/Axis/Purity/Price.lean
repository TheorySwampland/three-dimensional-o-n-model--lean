module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Twin.Inputs
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Twin.Center
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Twin.Inputs
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive reading in a box is priced by its prediction on the wall. The
reflected product of two copies has a bounded mean and is asymptotically
independent of every bounded reading far outside, uniformly in the reading.
No pointwise bound of the reading enters. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity

open Filter MeasureTheory NonGaussian StatisticalMechanics Stress.Fixed Stress.Fixed.Construction
open Recovery.Plane (face)
open Thermal.Exclusion.Detection.Mixing
open Selection.Network.Eliminate.Origin.Outside

local notation "Ω" => SpinConfiguration 2

/-- A nonnegative reading of a box with a bounded wall prediction. -/
structure Priced (s : ℕ) (X : Observable) (U : ℝ) : Prop where
  bounded : IsBoundedObservable X
  support : DependsOn X (box s : Set Site)
  nonneg : ∀ σ, 0 ≤ X σ
  price : prediction X s ≤ U

/-- Remote covariance of the reflected product, uniformly in the priced reading. -/
theorem centered {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) {U : ℝ}
    (hU : 0 < U) :
    ∃ D > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ K : ℕ, 4 ≤ K ∧ ∀ᶠ s : ℕ in atTop,
      ∀ p ≥ 16*s, ∀ X : Observable, Priced s X U →
        (∫ σ, twin p X σ ∂ν.toMeasure) ≤ D ∧
          ∀ H : Observable, IsBoundedObservable H → DependsOn H (box (K*p) : Set Site)ᶜ →
            (∀ σ, |H σ| ≤ 1) →
            |(∫ σ, twin p X σ * H σ ∂ν.toMeasure) -
              (∫ σ, twin p X σ ∂ν.toMeasure) * ∫ σ, H σ ∂ν.toMeasure| ≤ ε := by
  obtain ⟨B,hB,htwin⟩ := twin_price Current.bounded_twist
  obtain ⟨M,hM,hmean⟩ := Purify.mean_price Current.bounded_twist
  obtain ⟨E,hE,hext⟩ := exterior_prediction hν Current.bounded_twist
  let P := B^2*U^2
  have hP : 0 < P := by dsimp only [P]; positivity
  have hν₀ := free_unique hν NonGaussian.Threshold.free_at_chi
  have hνmean (Y : Observable) : Purify.mean Y = ∫ σ, Y σ ∂ν.toMeasure := by
    rw [hν₀]
    rfl
  refine ⟨M*P,mul_pos hM hP,?_⟩
  intro ε hε
  let η := ε/(E*P)
  have hη : 0 < η := div_pos hε (mul_pos hE hP)
  obtain ⟨m,hm,hcenter⟩ := Purify.centered_price Current.bounded_twist hη
  obtain ⟨n,hcenter⟩ := eventually_atTop.mp hcenter
  obtain ⟨k,hext⟩ := eventually_atTop.mp hext
  refine ⟨32*m,by omega,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop n,eventually_ge_atTop k]
    with s hs hsn hsk p hp X hX
  let A := twin p X
  let t := m*(4*p)
  have hA := twin_bounded p hX.bounded
  have hAs := twin_support hX.support (by omega : s ≤ p)
  have hAp : prediction A (4*p) ≤ P := by
    refine (htwin s hs p hp X hX.bounded hX.support).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (prediction_nonneg _ _) hX.price 2) (sq_nonneg _)
  have hma := hmean (4*p) (by omega) A hA hAs
  rw [hνmean] at hma
  refine ⟨(le_abs_self _).trans (hma.trans (mul_le_mul_of_nonneg_left hAp hM.le)),?_⟩
  intro H hH hh hunit
  let a := ∫ σ, A σ ∂ν.toMeasure
  let Z := A - Purify.constant a
  have ht : 4*p ≤ t := Nat.le_mul_of_pos_left _ hm
  have hZ : IsBoundedObservable Z := hA.sub (Purify.bounded_constant _)
  have hz : DependsOn Z (box t : Set Site) :=
    fun _ _ h => congrArg (· - a) ((dependsOn_box_mono ht hAs) h)
  have hsmall := hcenter (4*p) (by omega) A hA hAs
  rw [hνmean] at hsmall
  have hpZ : prediction Z t ≤ η*P :=
    hsmall.trans (mul_le_mul_of_nonneg_left hAp hη.le)
  have hh' : DependsOn H (box (8*t) : Set Site)ᶜ := by
    have h : 8*t = (32*m)*p := by dsimp only [t]; ring
    rwa [h]
  have he := hext t (by omega) Z H hZ hz hH hh' hunit
  have hsplit : (∫ σ, Z σ * H σ ∂ν.toMeasure) =
      (∫ σ, A σ * H σ ∂ν.toMeasure) - a * ∫ σ, H σ ∂ν.toMeasure := by
    simp only [Z,Pi.sub_apply,Purify.constant,sub_mul]
    rw [integral_sub ((hA.mul hH).integrable _) ((hH.integrable _).const_mul _),
      integral_const_mul]
  change |(∫ σ, A σ * H σ ∂ν.toMeasure) - a * ∫ σ, H σ ∂ν.toMeasure| ≤ ε
  rw [← hsplit]
  refine he.trans ((mul_le_mul_of_nonneg_left hpZ hE.le).trans_eq ?_)
  calc
    E*(η*P) = η*(E*P) := by ring
    _ = ε := div_mul_cancel₀ _ (mul_pos hE hP).ne'

/-- Remote tests and the square density of the plane vector of a priced reading. -/
theorem inputs {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) {U : ℝ}
    (hU : 0 < U) :
    ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ K : ℕ, 4 ≤ K ∧ ∀ᶠ s : ℕ in atTop,
      ∀ p ≥ 16*s, ∀ X : Observable, Priced s X U →
        DependsOn (twin p X) (box (K*p) : Set Site) ∧
        (∀ f : Observable, IsBoundedObservable f → DependsOn f (box (K*p) : Set Site)ᶜ →
          (∀ σ, f σ ∈ Set.Icc (0 : ℝ) 2) →
          (∫ σ, twin p X σ * f σ ∂ν.toMeasure) ≤ C * (∫ σ, f σ ∂ν.toMeasure) + 2*δ) ∧
        ∀ hX : IsBoundedObservable X,
          ‖V ν p X hX‖ ≤ Real.sqrt C ∧
          (∀ᵐ σ ∂ν.toMeasure, ∃ t : ℝ, 0 ≤ t ∧ (V ν p X hX).val σ = (t : ℂ)) ∧
          ∀ D : Set Ω, MeasurableSet[face] D →
            (∫ σ in D, ‖(V ν p X hX).val σ‖^2 ∂ν.toMeasure) = ∫ σ in D, twin p X σ ∂ν.toMeasure := by
  obtain ⟨C,hC,hcenter⟩ := centered hν hU
  refine ⟨C,hC,fun δ hδ => ?_⟩
  obtain ⟨K,hK,h⟩ := hcenter δ hδ
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with s hs p hp X hX
  let A := twin p X
  obtain ⟨hm,hout⟩ := hs p hp X hX
  have hsp : s ≤ p := by omega
  refine ⟨dependsOn_box_mono (Nat.mul_le_mul_right p hK) (twin_support hX.support hsp),?_,?_⟩
  · intro f hfb hfs hfp
    let H : Observable := (1/2 : ℝ) • f
    have hHb : IsBoundedObservable H := hfb.smul _
    have hHs : DependsOn H (box (K*p) : Set Site)ᶜ :=
      fun _ _ he => congrArg ((1/2 : ℝ) * ·) (hfs he)
    have hH (σ : Ω) : |H σ| ≤ 1 := by
      change |(1/2 : ℝ)*f σ| ≤ 1
      have hn := (hfp σ).1
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hn)]
      linarith only [(hfp σ).2]
    have hc := (abs_le.mp (hout H hHb hHs hH)).2
    have h₁ : (∫ σ, A σ * H σ ∂ν.toMeasure) = (1/2 : ℝ) * ∫ σ, A σ * f σ ∂ν.toMeasure := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun σ => mul_left_comm (A σ) (1/2 : ℝ) (f σ))
    have h₂ : (∫ σ, H σ ∂ν.toMeasure) = (1/2 : ℝ) * ∫ σ, f σ ∂ν.toMeasure :=
      integral_const_mul _ _
    change (∫ σ, A σ * H σ ∂ν.toMeasure) -
      (∫ σ, A σ ∂ν.toMeasure) * (∫ σ, H σ ∂ν.toMeasure) ≤ δ at hc
    rw [h₁,h₂] at hc
    have hmf : (∫ σ, A σ ∂ν.toMeasure)*(∫ σ, f σ ∂ν.toMeasure) ≤
        C*(∫ σ, f σ ∂ν.toMeasure) :=
      mul_le_mul_of_nonneg_right hm (integral_nonneg fun σ => (hfp σ).1)
    linarith only [hc,hmf]
  · intro hb
    have hd (D : Set Ω) (hD : MeasurableSet[face] D) :
        (∫ σ in D, ‖(V ν p X hb).val σ‖^2 ∂ν.toMeasure) = ∫ σ in D, A σ ∂ν.toMeasure :=
      V_density hν p X hb hX.support hsp hD
    refine ⟨?_,?_,hd⟩
    · have hs := hd Set.univ MeasurableSet.univ
      simp only [setIntegral_univ, ← whole_norm_sq] at hs
      have hh := Real.sqrt_le_sqrt (hs.le.trans hm)
      rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hh
    · filter_upwards [V_nonneg ν p X hb hX.nonneg] with σ hσ
      refine ⟨((V ν p X hb).val σ).re,hσ.1,?_⟩
      exact Complex.ext rfl hσ.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity
end
