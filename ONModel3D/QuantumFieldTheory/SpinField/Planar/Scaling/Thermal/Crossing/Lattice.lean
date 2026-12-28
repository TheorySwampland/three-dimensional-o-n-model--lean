module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Floor
public import Mathlib.MeasureTheory.Function.EssSup

/-! T41 for a single magnetic subsequence. The lattice input gives
the Wick comparison, so only the nonzero-spin part of the unitarity
bound is required in addition to the radial resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction NonGaussian NonGaussian.Pairing Filter MeasureTheory

namespace Spectrum

/-- The nonzero-spin bound in the radial representation. The spin-zero
floor is deliberately excluded. -/
def SpinBound (μ : Spectrum) : Prop :=
  ∀ g, ∀ᵐ x ∂μ g, x.2 ≠ 0 → (x.2 : ℝ) + 1 ≤ x.1

/-- Lower endpoint detected by the nonvacuum real dipole. This need not
be defined by an eigenvector. -/
def dipoleFloor (μ : Spectrum) : ℝ := essInf Prod.fst (μ .singlet)

end Spectrum

open Spectrum

variable {σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ e : ℝ} {μ : Spectrum}

theorem Resolution.supported (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hw : WordBound σ) (hu : Stress.UnitCovariance σ Δ)
    (hl : 1 / 2 < Δ) (hs : SpinBound μ) : Supported μ := by
  intro g
  have h₀ : ∀ᵐ x ∂μ g, x.2 = 0 → 2 * Δ ≤ x.1 := by
    by_cases hg : g = .odd
    · subst g
      filter_upwards [h.parity hm hk .odd] with x hx hzero
      simp [Sector.parity, hzero] at hx
    · exact (h.even_floor hm hk hw hu (by linarith) g hg).mono fun x hx _ => hx
  filter_upwards [h.parity hm hk g, hs g, h₀] with x hx hspin hz
  refine ⟨hx, ?_⟩
  by_cases he : x.2 = 0
  · rw [he, Nat.cast_zero, zero_add]
    exact le_trans (by linarith) (hz he)
  · exact hspin he

/-- Positive mass in a band known from both sides. -/
theorem Resolution.scalar_band (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hc : Conformal K Δ)
    (hw : WordBound σ) (hu : Stress.UnitCovariance σ Δ) (hs : SpinBound μ)
    (hl : 1 / 2 < Δ) (hh : Δ ≤ 3 / 4) :
    0 < μ .singlet {x | x.2 = 0 ∧ 2 * Δ ≤ x.1 ∧ x.1 < min (4 * Δ) (11 / 4)} := by
  have hp := h.expansion.scalar_band hm hk hc (h.supported hm hk hw hu hl hs) hl hh
  refine lt_of_lt_of_le hp (measure_mono_ae ?_)
  filter_upwards [h.even_floor hm hk hw hu (by linarith) .singlet (by decide)] with x hx hz
  exact ⟨hz.1, hx, hz.2.2⟩

/-- The lower endpoint of the real dipole measure belongs to the
interval, including the strict inequalities at both upper thresholds. -/
theorem Resolution.dipole_interval (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hc : Conformal K Δ)
    (hw : WordBound σ) (hu : Stress.UnitCovariance σ Δ) (hs : SpinBound μ)
    (hl : 1 / 2 < Δ) (hh : Δ ≤ 3 / 4) :
    2 * Δ ≤ dipoleFloor μ ∧ dipoleFloor μ < min (4 * Δ) (11 / 4) := by
  have he := h.even_floor hm hk hw hu (by linarith) .singlet (by decide)
  have hb : IsBoundedUnder (· ≥ ·) (ae (μ .singlet)) Prod.fst := ⟨2 * Δ, he⟩
  have hcob : IsCoboundedUnder (· ≥ ·) (ae (μ .singlet)) Prod.fst := by
    refine ⟨min (4 * Δ) (11 / 4), fun b hlow => ?_⟩
    have hle : ∀ᵐ x ∂μ .singlet, b ≤ x.1 := hlow
    exact (h.expansion.strict_upper hm hk hc (h.supported hm hk hw hu hl hs) hl hh hle).le
  exact ⟨le_essInf_of_ae_le _ he hcob,
    h.expansion.strict_upper hm hk hc (h.supported hm hk hw hu hl hs) hl hh (ae_essInf_le hb)⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}

/-- No full-limit hypothesis is needed. Each positive field
normalization is allowed on the realizing sequence. -/
theorem Resolution.lattice_band (h : Resolution (K 4) Δ μ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hlim : HasFieldLimit atTop (fun i => law ν S z (a i)) σ)
    (hm : RepresentsMoments σ M) (hk : RepresentsSeparated M K) (hc : Conformal K Δ)
    (hu : Stress.UnitCovariance σ Δ) (hs : SpinBound μ) (hl : 1 / 2 < Δ) (hh : Δ ≤ 3 / 4) :
    0 < μ .singlet {x | x.2 = 0 ∧ 2 * Δ ≤ x.1 ∧ x.1 < min (4 * Δ) (11 / 4)} :=
  h.scalar_band hm hk hc (WordBound.of_tendsto hlim
    (Eventually.of_forall fun i => Compact.law_wordBound hν hS z (a i))) hu hs hl hh

/-- If `e` bounds the singlet energies from below in the full magnetic
space, the same inequality holds on the dipole. The strict upper bound
then follows from the four-point test on this one subsequence. -/
theorem Resolution.lattice_upper (h : Resolution (K 4) Δ μ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hlim : HasFieldLimit atTop (fun i => law ν S z (a i)) σ)
    (hm : RepresentsMoments σ M) (hk : RepresentsSeparated M K) (hc : Conformal K Δ)
    (hu : Stress.UnitCovariance σ Δ) (hs : SpinBound μ) (hl : 1 / 2 < Δ) (hh : Δ ≤ 3 / 4)
    (he : ∀ᵐ x ∂μ .singlet, e ≤ x.1) :
    e < min (4 * Δ) (11 / 4) := by
  have hw := WordBound.of_tendsto hlim
    (Eventually.of_forall fun i => Compact.law_wordBound hν hS z (a i))
  exact h.expansion.strict_upper hm hk hc (h.supported hm hk hw hu hl hs) hl hh he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
