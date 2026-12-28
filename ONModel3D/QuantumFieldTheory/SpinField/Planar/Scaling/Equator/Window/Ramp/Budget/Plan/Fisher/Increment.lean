module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Endpoint

/-! # Gaussian information increments for a fixed magnetic record

Integrating over the added true-spin reading compares the two
posterior output energies. At zero amplitude their difference vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open UniqueCFT.Entropy (cmi)
open NonGaussian (betaChi)
open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Construction.Posterior.Precision
open Shell.Fisher (increment curve delta)

variable {K E : Type} [Fintype K] [MeasurableSpace E]

private theorem zero_energy (μ : Channel.State) :
    energy μ (0 : K → Channel.Field → ℝ) =
      ∫ z : K → ℝ, Real.log (Heat.pdf 1 0 z) ∂Heat.noise K := by
  let S := (0 : K → Channel.Field → ℝ)
  have hc (i) : Continuous (S i) := continuous_const
  have hr (p : Stress.Fixed.Construction.Posterior.Precision.Sample Channel.Field K) : report S p = p.2 := by
    funext i
    simp [report_apply, S]
  have he (p : Stress.Fixed.Construction.Posterior.Precision.Sample Channel.Field K) :
      logOutput μ S p = Real.log (Heat.pdf 1 0 p.2) := by
    have hs (σ) : signal S σ = 0 := rfl
    simp only [logOutput, hr, Heat.density, hs, integral_const, probReal_univ, one_smul]
  rw [energy, integral_prod _ (integrable_logOutput μ hc)]
  simp only [he, integral_const, probReal_univ, one_smul]

theorem increment_endpoint (μ : Channel.State) (π : ProbabilityMeasure E) (T : E → Channel.State)
    (ht : Measurable fun e => (T e).toMeasure) {S : K → Channel.Field → ℝ}
    (hs : ∀ i, Continuous (S i)) :
    increment μ π T S 0 1 = (∫ e, energy (T e) S ∂π.toMeasure) - energy μ S := by
  have h₀ : curve S 0 1 0 = 0 := by
    funext i σ
    simp [curve, Shell.Fisher.draw, Shell.Fisher.amplitude]
  have h₁ : curve S 0 1 1 = S := by
    funext i σ
    simp [curve, Shell.Fisher.draw, Shell.Fisher.amplitude]
  have hi := Shell.Fisher.delta_integrable μ π T ht hs
    (le_rfl : (0 : K → ℝ) ≤ 0) (show (0 : K → ℝ) ≤ 1 from fun _ => zero_le_one)
  simp only [delta, h₀, h₁, zero_energy, sub_self, sub_zero] at hi
  have he : Integrable (fun e => energy (T e) S) π.toMeasure := by
    exact (hi.add (integrable_const (energy μ S))).congr
      (ae_of_all _ fun e => sub_add_cancel _ _)
  simp only [increment, h₀, h₁, zero_energy, sub_self, sub_zero,
    integral_sub he (integrable_const _), integral_const, probReal_univ, one_smul]

variable {ν : Channel.State} {U J P : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    (X : ℝ) (Y : Panel)

theorem cmi_increment (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U) (hp : P ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hy : Y.support ⊆ U) (he : Disjoint D Y.read.toRight) :
    let f := fun p => increment (state ν X U J D A p) (angleLaw ν X U J D A p (P \ J))
      (refined ν X U J D A p (P \ J)) (input X Y) 0 1
    Integrable f (Magnetic.law ν X A) ∧
      cmi (localH ν X U) (old (truth P)) (labels (White.labels J D) A) (old Y.read) =
        ∫ p, f p ∂Magnetic.law ν X A := by
  let Q := P \ J
  have hq : Q ⊆ U := sdiff_subset.trans hp
  have hv := union_subset hj hq
  obtain ⟨hm,hi,_⟩ := energy_data X Y hν hv hd ha hy he
  have hn := (energy_data X Y hν hj hd ha hy he).2.1
  obtain ⟨hr,ht⟩ := Shell.Fisher.read_integral X hν hj hq hd ha hm
    (energy_on ν X Y hv hd ha hy he) hi
  have hu (p : Magnetic.Sample) :=
    increment_endpoint (state ν X U J D A p) (angleLaw ν X U J D A p (P \ J))
      (refined ν X U J D A p (P \ J)) (refined_measurable ..) (continuous_input X Y)
  dsimp only
  simp_rw [hu]
  refine ⟨hr.sub hn, ?_⟩
  refine (cmi_energy X Y hν hj hp hd ha hy he).trans ((Eq.trans ?_ (integral_sub hr hn).symm))
  rw [ht, show J ∪ Q = J ∪ P by exact union_sdiff_self_eq_union]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher
end
