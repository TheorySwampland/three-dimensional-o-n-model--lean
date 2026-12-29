module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Zero

/-! The vacuum and first reading give two columns of a single physical contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open Critical Scaling Strong Filter MeasureTheory
open Recovery.Plane.Embedding
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open scoped Topology ComplexInnerProductSpace

open Footprint (patchGerm planeLift)
open Separation.Transfer (Square)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Light.Plane (Whole timeTranslate)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {K : Set ℂ} (A : Strip a K)
    {h h₂ : Lp ℝ 2 μ.toMeasure} (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hh₂ : h₂ ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ 1)
    (hsq : ⇑h₂ =ᵐ[μ.toMeasure] fun ω => (h ω)^2)

local notation "J" => sector r hν hS ha hl hn hu hv ht he

include hb hsq in
theorem Strip.columns (hs : Square ρ (fun n => A.F n ∘ π n) (⇑h ∘ G)) :
    A.insertion hν hv (ht.mono_left hu) (J (vacuum μ)) = J (realVector h hh) ∧
    A.insertion hν hv (ht.mono_left hu) (J (realVector h hh)) = J (realVector h₂ hh₂) := by
  obtain ⟨H,hH,hbH,heH⟩ := exists_bounded_representative μ h hh hb
  have hlH : Tendsto (fun n => ∫ ξ, (A.F n (π n ξ) - H (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
    refine hs.limit.congr fun n => integral_congr_ae ?_
    filter_upwards [r.field.quasiMeasurePreserving.ae_eq_comp heH] with ξ hξ
    exact congrArg (fun v : ℝ => (A.F n (π n ξ) - v)^2) hξ
  have hact := A.insertion_sector r hν hS ha hl hn hu hv ht he hH hbH hlH
  rw [hact,hact,multiplier_vacuum μ H hH hbH h hh heH,
    multiplier_square μ H hH hbH h h₂ hh hh₂ heH hsq]
  exact ⟨rfl,rfl⟩

include r hν hS ha hl hb in
theorem of_germ (hg : h ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' K))
    2 μ.toMeasure) :
    ∃ B : Strip a K, Square ρ (fun n => B.F n ∘ π n) (⇑h ∘ G) := by
  refine exists_strip r hν hS ha hl h ?_ hb
  exact (mem_lpMeas_iff_aestronglyMeasurable.mp hg).mono
    (Footprint.le_completed ((Footprint.germ_le_zeroRecord K).trans zeroRecord_le))

include hb hsq in
theorem of_patch (hg : h ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' K))
    2 μ.toMeasure) :
    ∃ B : Strip a K, Square ρ (fun n => B.F n ∘ π n) (⇑h ∘ G) ∧
    B.insertion hν hv (ht.mono_left hu) (J (vacuum μ)) = J (realVector h hh) ∧
    B.insertion hν hv (ht.mono_left hu) (J (realVector h hh)) = J (realVector h₂ hh₂) := by
  obtain ⟨B,hB⟩ := of_germ r hν hS ha hl hb hg
  exact ⟨B,hB,B.columns r hν hS ha hl hn hu hv ht he hh hh₂ hb hsq hB⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
