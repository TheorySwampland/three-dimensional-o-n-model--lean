module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Series
public import Mathlib.MeasureTheory.Integral.Pi

/-! Expand the actual positive weight at fixed holes. Each
coefficient is the integral of a signed lattice word on a finite
product of compact balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Critical Stress.Fixed
open Equator.Quiet.Profile (amp amp_pos)
open Equator.Quiet.Profile.Insertion (Frame CompactSource kernel)
open Source.Insertion (kernel_integrable kernel_measurable)
open Source.Lattice (siteAt)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

variable {F : Frame} {f : Point 2 → ℝ} {δ R M : ℝ} {m n : ℕ} {y : Config 2 m}

open Stress.Fixed.Construction
open Mixed (Symbol slot)

variable {X : Observable} (v : Fin m → Symbol) (z : Fin m → Site) {g : Point 2 → ℝ}

def post (F : Frame) (X : Observable) (v : Fin m → Symbol) (z : Fin m → Site) :=
  Transfer.group (slot F.ν F.t X ∘ v) z Finset.univ

theorem post_bounded (F : Frame) (hX : IsBoundedObservable X) :
    IsBoundedObservable (post F X v z) :=
  Transfer.group_bounded (fun _ => Mixed.slot_bounded hX _) _ _

theorem word_eq (F : Frame) (X : Observable) (x : Config 2 n) :
    word F X v z x =
      ∫ σ, post F X v z σ * ∏ j, valueAt F (x j) σ ∂F.ν.toMeasure := by
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [readings, labels, locations, Function.comp_apply, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, post, Transfer.group, slot, valueAt_eq]

def integrand (F : Frame) (X : Observable) (v : Fin m → Symbol) (z : Fin m → Site)
    (g : Point 2 → ℝ) (x : Config 2 n) (σ : SpinConfiguration 2) :=
  post F X v z σ * ∏ j, g (x j) * valueAt F (x j) σ

theorem integrand_integrable (F : Frame) (hX : IsBoundedObservable X)
    (hg : Holes δ R M y g) (n : ℕ) :
    Integrable (Function.uncurry (integrand F X v z g))
      ((volumeBox R n).prod F.ν.toMeasure) := by
  obtain ⟨hm, U, hu⟩ := post_bounded v z F hX
  refine (integrable_const (U * (M * (amp F.ν F.t)⁻¹)^n)).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ((hm.comp measurable_snd).mul
      (Finset.measurable_prod _ fun i _ => ?_))
    have hi : Measurable (fun p : Config 2 n × SpinConfiguration 2 => p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    exact (hg.measurable.comp hi).mul ((valueAt_measurable F).comp
      (hi.prodMk measurable_snd))
  filter_upwards with p
  change ‖integrand _ _ _ _ _ p.1 p.2‖ ≤ _
  rw [integrand, norm_mul, norm_prod]
  refine mul_le_mul ((Real.norm_eq_abs _).le.trans (hu _)) ?_
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((abs_nonneg _).trans (hu p.2))
  rw [← Fin.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_mul, Real.norm_eq_abs (g _)]
  exact mul_le_mul (hg.bound _) (valueAt_bound ..) (norm_nonneg _) hg.positive.le

theorem term_eq (hX : IsBoundedObservable X) (hg : Holes δ R M y g)
    (he : ∀ σ, F.field f σ = ∫ x, g x * valueAt F x σ) (n : ℕ) :
    Gap.Pressure.term F.ν (post F X v z) (F.field f) n = expansion F X v z g R n := by
  have hi (σ) : (∫ x, g x * valueAt F x σ ∂box R) = F.field f σ := by
    rw [he, box]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => mul_eq_zero_of_left
      (Classical.byContradiction fun h => hx (hg.support _ h)) _)
  unfold Gap.Pressure.term Gap.pairing expansion
  congr 1
  calc
    _ = ∫ σ, ∫ x, integrand F X v z g x σ ∂volumeBox R n ∂F.ν.toMeasure := by
      refine integral_congr_ae (.of_forall fun σ => ?_)
      have hp : (∫ x : Config 2 n, ∏ j, g (x j) * valueAt F (x j) σ ∂volumeBox R n) =
          (F.field f σ)^n := by
        rw [volumeBox, integral_fintype_prod_eq_pow (fun w => g w * valueAt F w σ),
          hi, Fintype.card_fin]
      simp only [integrand, integral_const_mul, hp]
    _ = ∫ x, ∫ σ, integrand F X v z g x σ ∂F.ν.toMeasure ∂volumeBox R n :=
      (integral_integral_swap (integrand_integrable v z F hX hg n)).symm
    _ = _ := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      rw [discrete, word_eq, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      rw [integrand, Finset.prod_mul_distrib, mul_comm (∏ i, g (x i)), ← mul_assoc]

theorem expand (hρ : 0 < F.ρ) (hX : IsBoundedObservable X) (hf : CompactSource f)
    (hg : Holes δ R M y (spread F.ρ f)) :
    (∑' n, expansion F X v z (spread F.ρ f) R n) =
      ∫ σ, post F X v z σ * F.weight f σ ∂F.ν.toMeasure := by
  simp_rw [← term_eq v z hX hg (convolve hρ hf.integrable)]
  exact (Gap.Pressure.real_expansion _ (post_bounded v z F hX)
    (field_continuous hρ hf)).tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
