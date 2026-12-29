module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Limits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Scalar.Coupled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Scalar.Project

/-! A local lattice test times a magnetically convergent weight has a magnetic scalar
projection on a transported, separated observation record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Critical Filter MeasureTheory Set Bornology
open Plane.Bridge (Config)
open NonGaussian (betaChi)
open Recovery.Plane (Realization Transports)
open Recovery.Plane.Contact (sampledInformation pieces)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Strong.Mesh (field)
open Recovery.Relay.Label (clip clip_nonneg clip_le_one clip_eq measurable_clip condExp_unit)
open scoped Topology

/-- The conditional product of bounded unit readings is magnetic when the arbitrary
local test and the conditioning record have separated compact supports. -/
theorem aligned_project_unit {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π g (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    {C Z H : Set ℂ} (hC : IsCompact C) (hZ : IsCompact Z) (hCZ : Disjoint C Z)
    (hH : IsBounded H)
    {V : Ultrafilter ι} {j : ι → ℕ} {d W : ι → Config → ℝ} {D : ℕ → MeasurableSpace Config}
    (hd : ∀ p, Measurable[sampledInformation (a (j p)) C] (d p))
    (hdb : ∀ p σ, 0 ≤ d p σ ∧ d p σ ≤ 1)
    (hW : ∀ p, Measurable[sampledInformation (a (j p)) H] (W p))
    (hWb : ∀ p σ, 0 ≤ W p σ ∧ W p σ ≤ 1)
    (hScalarW : Scalar ρ μ π g j V W)
    (hDZ : ∀ n, D n ≤ sampledInformation (a n) Z)
    {J : MeasurableSpace (Field 2)} (hD : Transports ρ ν.toMeasure μ π g D J)
    (hj : Tendsto j V atTop) :
    Scalar ρ μ π g j V (fun p => ν.toMeasure[fun σ => d p σ * W p σ | D (j p)]) := by
  let _ : MeasurableSpace (Field 2) := instMeasurableSpaceField 2
  have hWM (p : ι) : Measurable (W p) := (hW p).mono (Recovery.Cell.information_le _) le_rfl
  obtain ⟨x,hx⟩ := hScalarW
  have hObs := observation_support r hν hS ha hlim hμ hj hH hW
    (fun p σ => (abs_of_nonneg (hWb p σ).1).le.trans (hWb p σ).2) hx
  obtain ⟨H₀,_,_,_,hpieces⟩ := hObs.2 univ isOpen_univ (subset_univ _)
  have hL := Scalar.mean_abs_tendsto r.mesh r.field (fun p => mem_unit (hWM p) (hWb p))
    (Lp.memLp x) hx
  let F (p : ι) (σ : Config) := d p σ * W p σ
  have hFm (p : ι) : Measurable (F p) := ((hd p).mono (Recovery.Cell.information_le _) le_rfl).mul (hWM p)
  have hFb (p : ι) (σ : Config) : 0 ≤ F p σ ∧ F p σ ≤ 1 :=
    ⟨mul_nonneg (hdb p σ).1 (hWb p σ).1,
      (mul_le_of_le_one_right (hdb p σ).1 (hWb p σ).2).trans (hdb p σ).2⟩
  let c (p : ι) := ν.toMeasure[F p | D (j p)]
  let c₀ (p : ι) := clip ∘ c p
  have hc (p : ι) : Measurable[D (j p)] (c p) := stronglyMeasurable_condExp.measurable
  have hc₀ (p : ι) : Measurable (c₀ p) := measurable_clip.comp ((hc p).mono (hD.le _) le_rfl)
  have hcEq (p : ι) : c₀ p =ᵐ[ν.toMeasure] c p :=
    (condExp_unit (hD.le _) (hFm p) (hFb p)).mono fun σ hσ => clip_eq hσ.1 hσ.2
  have hS₀ : Scalar ρ μ π g j V c₀ := by
    refine Scalar.of_coupled_approx r.mesh r.field hc₀ zero_le_one
      (fun p σ => (abs_of_nonneg (clip_nonneg _)).le.trans (clip_le_one _)) ?_
    intro ε hε
    obtain ⟨u,hu,hub,herr⟩ := aligned_prediction_limits r hν hS ha hlim hμ ht he hi hC hZ hCZ
      hd hdb hWM hWb ⟨x,hL,hpieces⟩ hDZ hD hj hε
    refine ⟨u,hu.mono hD.limit le_rfl,fun φ => (abs_of_nonneg (hub φ).1).le.trans (hub φ).2,?_⟩
    refine herr.mono fun p hp => ?_
    have hEq : (∫ ξ, |c₀ p (π (j p) ξ) - u (g ξ)| ∂ρ) =
        ∫ ξ, |c p (π (j p) ξ) - u (g ξ)| ∂ρ := by
      apply integral_congr_ae
      filter_upwards [(r.mesh (j p)).quasiMeasurePreserving.ae_eq_comp (hcEq p)] with ξ hξ
      change c₀ p (π (j p) ξ) = c p (π (j p) ξ) at hξ
      exact congrArg (fun b => |b - u (g ξ)|) hξ
    exact hEq.trans_le hp
  exact hS₀.congr r.mesh (.of_forall hcEq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
