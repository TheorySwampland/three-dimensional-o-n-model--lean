module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Region.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Integrable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground.Trace

/-! The paired singularity is integrable at the endpoint magnetic
dimension as well. The resulting strong initial readings remain in
the alternating neutral sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

namespace Initial

variable {a : Sheet} {R : Region a} {M : ℝ}

open Thermal.Dose.Neutral.Dipole (vacuum)
open Thermal.Dose.Neutral.Fourier (Label Cut charge)
open Thermal.Dose.Leg.Insert (neutral)
open Double (wedge skew)

theorem second_integrable (p : Profile K Δ) (hu : Δ ≤ 3/4) (R : Region a)
    (hne : R.site.Nonempty) {κ : Location → ℝ} (hκ : Continuous κ) :
    IntegrableOn (fun u => (κ u.1 * κ u.2) • quadratic K Δ a u) R.clear := by
  obtain ⟨M,hM⟩ := bounds Δ R hne
  have hs : R.clear ⊆ R.square := Set.inter_subset_left
  have hi : IntegrableOn (singularity Δ) R.square :=
    pair_integrable (lt_trans (by norm_num) p.lower) hu _ _ R.compact_left R.compact_right
  have ht : Continuous (fun u : Location × Location => κ u.1 * κ u.2) :=
    (hκ.comp continuous_fst).mul (hκ.comp continuous_snd)
  obtain ⟨C,hC⟩ := R.square_compact.exists_bound_of_continuousOn ht.continuousOn
  refine ((hi.mono_set hs).const_mul (C * (cost M 4 * cost M (4+a.n)))).mono'
    ((ht.continuousOn.smul (quadratic_on p.geometry R)).aestronglyMeasurable
      R.clear_measurable) ?_
  filter_upwards [ae_restrict_mem R.clear_measurable] with u hu'
  rw [norm_smul,mul_assoc C]
  exact mul_le_mul (hC u hu'.1) (quadratic_bound p hM hu') (norm_nonneg _)
    ((norm_nonneg _).trans (hC u hu'.1))

private theorem integrate {X : Type} [MeasureSpace X] {S : Set X} (hs : MeasurableSet S)
    {f : X → Copies K Δ} (hi : IntegrableOn f S)
    (h : ∀ x ∈ S, f x ∈ skew (neutral K Δ)) :
    (∫ x in S, f x) ∈ skew (neutral K Δ) := by
  rw [Double.skew,← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
  rw [← integral_inner hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  have hm := h x hx
  rw [Double.skew,← Submodule.orthogonal_orthogonal_eq_closure] at hm
  exact hm u hu

theorem in_skew (p : Profile K Δ) (hu : Δ ≤ 3/4) :
    {v | Root K Δ v} ⊆ skew (neutral K Δ) := by
  intro v hv
  change Root K Δ v at hv
  have h0 (b : Sheet) (hb : charge b.q = 0) :
      basic K Δ b ∈ skew (neutral K Δ) :=
    Double.skew_mem (Thermal.Infrared.Wedge.Ground.vacuum_mem K Δ) (cosine_mem K Δ b hb)
  cases hv with
  | basic a ha => exact h0 a ha
  | @start a ha R hne κ hκ _ t =>
    let V := skew (neutral K Δ)
    have h₁ : first K Δ R κ ∈ V :=
      integrate R.site_compact.measurableSet (first_integrable p.geometry R hκ)
        (fun _ hx => V.smul_mem _ (linear_mem ha hx))
    have h₂ : second K Δ R κ ∈ V :=
      integrate R.clear_measurable (second_integrable p hu R hne hκ)
        (fun _ hx => V.smul_mem _ (quadratic_mem ha hx))
    exact V.add_mem (V.add_mem (h0 a ha) (V.smul_mem _ h₁)) (V.smul_mem _ h₂)

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
