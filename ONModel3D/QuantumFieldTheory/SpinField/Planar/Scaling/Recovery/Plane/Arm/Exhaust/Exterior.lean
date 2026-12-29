module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Exterior.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Exterior.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Dense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Bounded windows approximate magnetic observables of an unbounded
exterior while keeping every site away from a fixed smaller hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust

open Critical Filter MeasureTheory Set StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane (Realization)
open Equator.Contact.Outer (sites)
open Equator.Contact.Outer.Multiply (alignedPose rectangleRecord)
open Recovery.Block.Refresh (clip clip_bound measurable_clip)
open Recovery.Plane.Contact (planePosition)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Footprint (completed patch_le_zeroRecord)
open Recovery.Plane.Footprint.Approximation (read_completed)
open Recovery.Plane.Hole (Reading)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped Topology

private theorem rectangle_le_completed_zero (μ : FieldLaw 2) (D : Set ℂ) :
    rectangleRecord μ D ≤ completed μ zeroRecord :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => patch_le_zeroRecord μ _

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {t : ℕ → ℝ}

/-- A bounded magnetic reading of the exterior of an open hole admits
bounded-window approximants with an ordinary mean-square limit. The
window's closure misses the prescribed compact interior hole. -/
theorem exterior (r : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (hi : Expands r) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {Y K : Set ℂ} (hY : IsOpen Y) (hK : IsCompact K) (hKY : K ⊆ Y)
    {h : Field 2 → ℝ} (hh : Measurable[zeroRecord] h)
    (hb : ∀ φ, |h φ| ≤ 1) {ε : ℝ} (hε : 0 < ε) (b : ℕ → Reading)
    (hstay : ∀ᶠ i in U, ∀ j ∈ (b i).s, planePosition (a i) j.1 ∉ Y)
    (hlim : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - h (G ξ))^2 ∂ρ) U (𝓝 0)) :
    ∃ (D : Set ℂ) (h' : Field 2 → ℝ) (b' : ℕ → Reading),
      Sweep.Window D ∧ IsOpen D ∧ closure D ⊆ Kᶜ ∧ Measurable[zeroRecord] h' ∧
      (∀ φ, |h' φ| ≤ 1) ∧ lpNorm (h - h') 2 μ.toMeasure < ε ∧
      (∀ i j, j ∈ (b' i).s → j.1 ∈ sites t alignedPose D i ∧ planePosition (a i) j.1 ∉ K) ∧
      Square ρ (fun i ξ => (b' i).value (π i ξ)) (h' ∘ G) := by
  have hf := unit_memLp (μ := μ.toMeasure) (hh.mono zeroRecord_le le_rfl) hb
  let x := hf.toLp h
  obtain ⟨D,y,hD,ho,hDK,hy,hd⟩ := exterior_window r hν hS ha hl hn hu hY hK hKY
    (observations_of_exterior_tables r hf b hstay hlim) hε
  have hread := mem_lpMeas_iff_aestronglyMeasurable.mp hy
  have hzero := read_completed ((Lp.memLp y).integrable one_le_two) zeroRecord_le
    (hread.mono (rectangle_le_completed_zero μ D))
  obtain ⟨g,hg,hyg⟩ := hread
  obtain ⟨w,hw,hyw⟩ := hzero
  let h' := clip ∘ w
  have hwLp := (Lp.memLp y).ae_eq hyw
  have hbound : lpNorm (h-h') 2 μ.toMeasure ≤ lpNorm (h-w) 2 μ.toMeasure := by
    have hmono := lpNorm_mono_real (f := h-h') (hf.sub hwLp).norm fun φ => by
      simp only [Pi.sub_apply,Real.norm_eq_abs,h',Function.comp_apply,abs_sub_comm (h φ)]
      exact clip_distance (w φ) (hb φ)
    simpa only [lpNorm_norm (hf.sub hwLp).aestronglyMeasurable] using hmono
  have hnear : lpNorm (h-w) 2 μ.toMeasure < ε := by
    rw [← toReal_eLpNorm,← eLpNorm_congr_ae ((Lp.coeFn_sub x y).trans (hf.coeFn_toLp.sub hyw)),
      ← Lp.norm_def,← dist_eq_norm]
    exact hd
  obtain ⟨b',hfit,hs⟩ :=
    rectangle_reading r hi he hD ho (measurable_clip.comp hg.measurable) (fun _ => clip_bound _)
  have hrepr := r.field.quasiMeasurePreserving.ae_eq_comp
    ((hyg.symm.trans hyw).fun_comp clip)
  have hs' : Square ρ (fun i ξ => (b' i).value (π i ξ)) (h' ∘ G) := by
    refine ⟨hs.fixed.ae_eq hrepr,hs.varying,hs.limit.congr fun i => ?_⟩
    apply integral_congr_ae
    filter_upwards [hrepr] with ξ hξ
    change clip (g (G ξ)) = clip (w (G ξ)) at hξ
    change ((b' i).value (π i ξ) - clip (g (G ξ)))^2 =
      ((b' i).value (π i ξ) - clip (w (G ξ)))^2
    rw [hξ]
  refine ⟨D,h',b',hD,ho,hDK,measurable_clip.comp hw.measurable,fun _ => clip_bound _,
    hbound.trans_lt hnear,fun i j hj => ?_,hs'⟩
  have hsite := hfit i j hj
  exact ⟨hsite,hDK (subset_closure ((mem_aligned he hD i j.1).mp hsite))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust
end
