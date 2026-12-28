module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Inequality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard

/-! Integer combinations of critical lattice spin readings suffice for
the radial resolution and the nonzero-spin inequality. The same
magnetic cluster is kept for every combination and sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Equator.Rigid (line normalizedKernel)
open Crossing (Sector Spectrum Resolution)
open Reheat.Reconstruction.Spectral
open Finsupp (linearCombination)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {Q : FieldLaw 2} {Δ e : ℝ}

/-- Only one integer row is used, including when several radii or
several angles enter a single test. -/
def Tests (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (e : ℝ) : Prop :=
  ∀ (g : Sector) (d : Node →₀ ℤ), 0 ≤ linearCombination ℤ (mode (g := g) (e := e)) d →
    ∀ k : ℕ, ∃ᶠ i in atTop, check g (expand d) k betaChi (reciprocal (u i) (hu i))

theorem tests_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Uniqueness.Realizes ν S p u Q) (hu : 0 < line Q 1)
    (hs : Scales Q Δ) :
    Tests u h.pos e ↔ PositiveAt (spinLaw Q) Δ e := by
  have hr := row hν hS hp h hu
  have hl := linear_limit hr hS (spin_scales hu hs)
  constructor
  · intro ht g
    apply integer_iff.mpr
    intro d hd
    rw [← expand_apply]
    have h₀ : Tendsto (fun k : ℕ => 1 / (k+1:ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hz := h₀.neg
    rw [neg_zero] at hz
    refine le_of_tendsto' hz fun k => ?_
    exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
      (hl g (expand d)) (ht g d hd k)
  intro ht g d hd k
  have he := integer_iff.mp (ht g) d hd
  rw [← expand_apply] at he
  have hk : -(1 / (k+1:ℝ)) < 0 := neg_neg_of_pos (by positivity)
  exact ((hl g (expand d)).eventually_const_lt (hk.trans_le he)).frequently.mono
    fun _ h' => h'.le

theorem resolution_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Uniqueness.Realizes ν S p u Q) (hu : 0 < line Q 1)
    (hs : Scales Q Δ) :
    Tests u h.pos e ↔ ∃ μ : Spectrum, Resolution (normalizedKernel Q 4) Δ μ ∧
      Crossing.Spectrum.SpinBound μ ∧ ∀ᵐ x ∂μ .singlet, e ≤ x.1 := by
  rw [tests_iff hν hS hp h hu hs,positive_iff (row hν hS hp h hu) hS (spin_scales hu hs),
    kernel hν hS hp h.cluster hu]

theorem radial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Current.BoundedTwist) (h : Uniqueness.Realizes ν S p u Q)
    (hs : Scales Q Δ) (hc : Conformal (Equator.Magnetic.kernel Q) Δ) (hw : Tests u h.pos e) :
    ∃ (μ : Spectrum) (d : Radial Q Δ μ), d.K = normalizedKernel Q ∧
      ∀ᵐ x ∂μ .singlet, e ≤ x.1 := by
  obtain ⟨_,hg⟩ := Equator.Rigid.Growth.of_twist hν ht
  obtain ⟨hl,hh,hu,_⟩ := hg.calibrated hν hS hp h.cluster hs
  obtain ⟨μ,hr,hb,he⟩ := (resolution_iff hν hS hp h hu hs).mp hw
  obtain ⟨M,_,hm,hk⟩ := Equator.Rigid.normalized_reconstruction hν hS hp h.cluster hu
  exact ⟨μ,⟨⟨_,inv_pos.mpr (Real.sqrt_pos.mpr hu)⟩,M,_,hm.1,hk,
    Equator.Rigid.normalized_conformal hc,Equator.Rigid.normalized_axis hν hS hp h.cluster hu,
    hr,hb,by linarith only [hl,hg.gap],by linarith only [hh,hg.gap]⟩,rfl,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary
end
