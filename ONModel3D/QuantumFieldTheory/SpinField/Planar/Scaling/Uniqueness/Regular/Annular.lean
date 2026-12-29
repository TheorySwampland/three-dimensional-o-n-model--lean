module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Mass

/-! The critical annular and cosine trials fix the same pair of
dimensions in the heated tests and the radial selection argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Thermal Selection
open Equator.Law (dimension)
open Dose.Recovery (Annular Cosine candidate)
open Rank Rank.Radial
open Selection.Threshold (level)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (ha : Annular ν hS p)

include hν hS hp hw ha

open Reheat in
/-- On the actual limiting sequences only the observed dipole exponent
and the magnetic dimension of the critical law need be tested. -/
theorem charged_at_candidate
    (hl : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
      Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
      let Δ := dimension p Q
      let e := candidate p Q
      1/2 < Δ → Δ < 3/4 → 2*Δ < e → e + 1/1000 < min (4*Δ) (11/4) →
      Ratio (Unit.T ν) u (3-e) → ∀ η : ℝ, Strict (profile P) η →
        Heated.Calibration.Ratios h ∧ Heated.Expansion P Δ ∧
        ∃ E : Heat.SingleBond, Heat.Insertion h E ∧
          (∀ N : ℕ, ∃ M, Heated.Direction.Tests E N M) ∧
          ∃ κ ∈ Ico (max Δ (3/4-η/2)) (3/4), Heated.Measured h E κ) :
    Reheat.Charged ν S p := by
  intro u Q P h hz Δ e hd
  have hb := ha.recovers hν hp hw
  have hΔ := Equator.Law.dimension_eq hν hS hp h.cluster (hb.scales hν hp h.cluster hd)
  have he := (ha.energy hν hp hw h.cluster).trans hd.energy_eq
  subst Δ
  subst e
  exact hl u Q P h hz

/-- The radial family is extracted from the measured laws. Its
dimensions, normalized kernels and dipole energies coincide with the
ones used to calibrate both lattice trials. -/
theorem select_annular (hr : Cosine ν S p) (he : Reheat.Kelvin.End ν S p hS)
    (hl : Reheat.Charged ν S p)
    (hlocal : ∀ (σ : ↥(clusterLaws ν S p) → Crossing.Spectrum)
      (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (dimension p x.val) (σ x)),
      (∀ x, (d x).K = Equator.Rigid.normalizedKernel x.val ∧
        Bond.Detected x.val (dimension p x.val) (candidate p x.val)) →
      ∃ (U : Set ↥(clusterLaws ν S p)) (B : ↥(clusterLaws ν S p) → Set ℝ),
        IsOpen U ∧ U.Nonempty ∧
        (∀ x ∈ U, (∀ᶠ y in 𝓝 x, Radial.count d (symmetric hν hS hp d) y =
          Radial.count d (symmetric hν hS hp d) x) → 3 ∈ B x → CubicTest ν S p x.val) ∧
        ∀ x ∈ U, Projection.Regular (step d) (symmetric hν hS hp d) 3 x →
          (∀ᶠ y in 𝓝 x, Radial.count d (symmetric hν hS hp d) y =
            Radial.count d (symmetric hν hS hp d) x ∧ 3 ∉ B y) →
          Projection.Preparation (step d x) (symmetric hν hS hp d x ⊓ level (step d x) 3)
            (template d x) {3} → HasChart ν S p x.val) :
    ∃ Q, HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} ∧
      Bond.Detected Q (dimension p Q) (candidate p Q) ∧
      ∀ q : RealTest, q ≠ 0 → ∃ P : FieldLaw 2, clusterLaws ν S q = {P} := by
  obtain ⟨hb,hf⟩ := ha.joint hν hp hw hr
  have ht : ThermalInput ν S p hS := ⟨hb,Reheat.Input.of_kelvin hν hS hp hb hf he
    ((hl.actual hν hS hp hb hf).localTests hν hS hp hb)⟩
  have hd (x : ↥(clusterLaws ν S p)) :
      Bond.Detected x.val (dimension p x.val) (candidate p x.val) := by
    rw [ha.energy hν hp hw x.property]
    exact hb.exponents hν hp x.property
  choose σ d hn using fun x : ↥(clusterLaws ν S p) =>
    Dose.Recovery.spectral hν hS hp hw x.property
  obtain ⟨U,B,hu,hne,hs,hc⟩ := hlocal σ d fun x => ⟨(hn x).1,hd x⟩
  obtain ⟨k,C,hC,hflow⟩ := hf
  obtain ⟨Q,hQ,hsing⟩ := select_regular hν hS hp d B hu hne ht hC hflow hs hc
  have hm : Q ∈ clusterLaws ν S p := hsing.symm ▸ Set.mem_singleton _
  refine ⟨Q,hQ,hsing,hd ⟨Q,hm⟩,fun q hq => ?_⟩
  exact (full_limit_iff ν S hν hS q hq).2.2.2.1.mp
    ((full_limit_iff ν S hν hS p hp).2.2.2.1.mpr ⟨Q,hsing⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness
end
