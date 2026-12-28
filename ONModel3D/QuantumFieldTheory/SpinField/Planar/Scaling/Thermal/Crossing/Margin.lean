module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Lattice
import Mathlib.Tactic.FinCases

/-! A common numerical margin for T41. Check one additional segment
of width `1/1000` below the singlet threshold in each row. All nonzero
spins and both other channels keep their original tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open MeasureTheory Filter

namespace Margin

open Certificate

/-- The first and second endpoints in twentieths are `cut i - 1/50`
and `cut i`, respectively. -/
def segment (i : Fin 5) : Form := ⟨50 * cut i - 1, 50 * cut i, 50, 50⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
theorem checked (i : Fin 5) :
    checkSegment (coeff i .singlet) (upper i) 0 (segment i) = true := by
  fin_cases i <;> decide +kernel

/-- The improved upper threshold in the chosen interval. -/
def limit (i : Fin 5) : ℝ := (cut i : ℝ) / 20 - 1 / 1000

theorem coordinates (i : Fin 5) {E : ℝ} (hl : limit i ≤ E) (hu : E ≤ (cut i : ℝ) / 20) :
    ∃ x y, Coordinates (segment i) E x y := by
  have hd : 1 ≤ 50 * cut i := by unfold cut; split <;> omega
  unfold limit at hl
  refine ⟨cut i - 20 * E, 20 * E - cut i + 1 / 50, by linarith, by linarith, ?_, ?_⟩
  · simp only [segment, Nat.cast_sub hd, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  · simp only [segment, Nat.cast_ofNat]
    ring

theorem singlet_pos (i : Fin 5) {Δ E : ℝ} (hl : 1 / 2 ≤ Δ) (hu : Δ ≤ (upper i : ℝ) / 20)
    (he : limit i ≤ E) (he' : E ≤ (cut i : ℝ) / 20) :
    0 < combine (data i) .singlet Δ E 0 := by
  obtain ⟨x, y, hc⟩ := coordinates i he he'
  have h := segment_pos (checked i) hc (by unfold upper; omega) hl hu
  rw [polynomial_eq] at h
  exact pos_of_mul_pos_right h (by positivity)

/-- Nonnegativity outside the single improved spin-zero interval. -/
theorem nonneg (i : Fin 5) {Δ E : ℝ} {g : Sector} {l : ℕ} (hl : 1 / 2 ≤ Δ)
    (hu : Δ ≤ (upper i : ℝ) / 20) (hp : l % 2 = g.parity) (hs : (l : ℝ) + 1 ≤ E)
    (he : l = 0 → g = .singlet → limit i ≤ E) :
    0 ≤ combine (data i) g Δ E l := by
  by_cases hc : floorEnergy (cut i) g l ≤ E
  · exact (valid i).nonneg g Δ E l hl hu hp hc
  unfold floorEnergy at hc
  split at hc
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    exact (singlet_pos i hl hu (he rfl rfl) (le_of_not_ge hc)).le
  · exact (hc hs).elim

end Margin

namespace Spectrum

variable {ν : Spectrum} {Δ e : ℝ}

/-- The improved singlet band must have positive mass. -/
theorem Crosses.margin_band (h : Crosses ν Δ) (hs : Supported ν) (i : Fin 5)
    (hl : 1 / 2 ≤ Δ) (hu : Δ ≤ (upper i : ℝ) / 20) :
    0 < ν .singlet {x | x.2 = 0 ∧ x.1 < Margin.limit i} := by
  by_contra! hz
  have hgap : ∀ᵐ x ∂ν .singlet, ¬ (x.2 = 0 ∧ x.1 < Margin.limit i) := by
    simpa only [ae_iff, not_not] using nonpos_iff_eq_zero.mp hz
  have hn (g : Sector) : 0 ≤ pair ν (data i) Δ g := by
    apply integral_nonneg_of_ae
    have hsing : ∀ᵐ x ∂ν g, x.2 = 0 → g = .singlet → Margin.limit i ≤ x.1 := by
      by_cases he : g = .singlet
      · subst g
        exact hgap.mono fun _ hx h0 _ => le_of_not_gt fun he => hx ⟨h0, he⟩
      · exact Eventually.of_forall fun _ _ he' => (he he').elim
    filter_upwards [hs g, hsing] with x hx hg
    exact Margin.nonneg i hl hu hx.1 hx.2 hg
  have hpos := (valid i).vacuum Δ hl hu
  linarith only [hpos, hn .singlet, hn .odd, hn .charged, h.pair_eq_zero (admissible i)]

theorem Crosses.margin (h : Crosses ν Δ) (hs : Supported ν)
    (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4) (he : ∀ᵐ x ∂ν .singlet, e ≤ x.1) :
    e + 1 / 1000 < min (4 * Δ) (11 / 4) := by
  obtain ⟨i, hi, hd⟩ := select hl hu
  apply lt_of_lt_of_le _ hd
  by_contra! hle
  have hz : ∀ᵐ x ∂ν .singlet, ¬ (x.2 = 0 ∧ x.1 < Margin.limit i) := by
    filter_upwards [he] with x hx
    exact fun hbad => hbad.2.not_ge (by unfold Margin.limit; linarith)
  apply (h.margin_band hs i hl.le hi).ne'
  simpa only [ae_iff, not_not] using hz

end Spectrum

open Critical Critical.Interaction NonGaussian NonGaussian.Pairing Spectrum

variable {σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ e : ℝ} {μ : Spectrum}

/-- The same gap holds for any single field with a local expansion
and the spectral support conditions, independently of other fields. -/
theorem Expansion.margin (h : Expansion (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hc : Conformal K Δ) (hs : Supported μ)
    (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4) (he : ∀ᵐ x ∂μ .singlet, e ≤ x.1) :
    e + 1 / 1000 < min (4 * Δ) (11 / 4) :=
  ((h.of_moments hm hk hc).plane.reflects hs.damp h.converges.room).crosses
    hs.damp h.converges.room |>.margin hs.damp hl hu ((damp_ac μ .singlet).ae_le he)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}

/-- A uniform margin across magnetic subsequences. In particular the
upper part of the thermal gap needs no continuity of the singlet bottom. -/
theorem Resolution.lattice_margin (h : Resolution (K 4) Δ μ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hlim : HasFieldLimit atTop (fun i => law ν S z (a i)) σ)
    (hm : RepresentsMoments σ M) (hk : RepresentsSeparated M K) (hc : Conformal K Δ)
    (hu : Stress.UnitCovariance σ Δ) (hs : SpinBound μ) (hl : 1 / 2 < Δ) (hh : Δ ≤ 3 / 4)
    (he : ∀ᵐ x ∂μ .singlet, e ≤ x.1) :
    e + 1 / 1000 < min (4 * Δ) (11 / 4) := by
  have hw := WordBound.of_tendsto hlim
    (Eventually.of_forall fun i => Compact.law_wordBound hν hS z (a i))
  exact h.expansion.margin hm hk hc (h.supported hm hk hw hu hl hs) hl hh he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
