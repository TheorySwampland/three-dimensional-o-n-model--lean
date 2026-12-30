module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Geometric.Range

/-! The inversions of all centred disks, followed by the plane conjugation, normalize the
multipliers of the physical space when each of them acts on the plane vectors by a change
of the plane record. No statement on the algebras of other regions is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Rigid.Special
open Equator.Rigid.Special.Axis.Dilation (Space Speed core unit Reality.plane)
open Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Diamond.Domain
open UniqueCFT.Entropy.Pressure (heat)
open scoped Topology

open Planar.Recovery.Plane (space)

/-- Two changes of the record compose. -/
theorem Composes.trans {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μ : FieldLaw 2} {j : space μ →ₗᵢ[ℂ] H}
    {w w' : Motion H} (h : Composes j w) (h' : Composes j w') {q : Motion H} (hq : ∀ x, q x = w (w' x)) : Composes j q := by
  obtain ⟨u, h₁, h₂⟩ := h
  obtain ⟨u', h₁', h₂'⟩ := h'
  refine ⟨u'.trans u, fun x => by rw [hq, h₁', h₁]; rfl, fun F hF hb => ?_⟩
  obtain ⟨F', hF', hb', e₁⟩ := h₂ F hF hb
  obtain ⟨F'', hF'', hb'', e₂⟩ := h₂' F' hF' hb'
  exact ⟨F'', hF'', hb'', fun x => (e₁ (u' x)).trans (congrArg u (e₂ x))⟩

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net (Light.Plane.realize hν v₀ τ) N J
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hW τ
local notation "Θ" => Reality.plane hν v₀ τ


include r in
/-- The physical inversion and dilation normalize the multipliers. -/
theorem physical_geometric (K : UniqueCFT.Modular.Inclusion.Kinematics G) {V : ℝ → Motion (Hilbert hν v₀ τ)}
    (S₀ : Space G T V) (h : Speed G T) (hc : ∀ κ, Composes J (inverse (inversion h) Θ (scaling h) κ)) :
    Geometric D₀ (inversion h) Θ (scaling h) := by
  have S := physical_stage r hν hS ha hl hn hu hW ht he K S₀ h
  have T₀ := physical_room r hν hS ha hl hn hu hW ht he
  refine T₀.geometric S (fun A hA B hB => ?_) fun t => ?_
  · have h₁ : (inversion h).push ((Θ).push A) = (inverse (inversion h) Θ (scaling h) 0).conjStarAlgEquiv A := by
      refine ContinuousLinearMap.ext fun x => ?_
      have h₂ : (inverse (inversion h) Θ (scaling h) 0).symm x = inverse (inversion h) Θ (scaling h) 0 x := by
        rw [LinearIsometryEquiv.symm_apply_eq, S.inverse_twice]
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, h₂, inverse_apply, inverse_apply, mul_zero, (scaling h).zero]
      change (inversion h).act ((Θ).act (A ((Θ).act ((inversion h).act x)))) =
        (inversion h).act ((Θ).act (A ((inversion h).act ((Θ).act x))))
      rw [S.commute_flip]
    rw [h₁]
    exact plane_commute r hν hS ha hl hn hu hW ht he (hc 0) A hA B hB
  · refine plane_commute r hν hS ha hl hn hu hW ht he ((hc (t / 2)).trans (hc 0) fun x => ?_)
    have h₁ : inverse (inversion h) Θ (scaling h) 0 x = (inversion h).act ((Θ).act x) := by
      rw [inverse_apply, mul_zero, (scaling h).zero]
      rfl
    rw [h₁, inverse_apply, S.commute_flip, (inversion h).twice, (Θ).twice, mul_div_cancel₀ t two_ne_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
