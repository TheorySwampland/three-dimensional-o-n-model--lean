module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Dense

/-! The common germ of a finite separated family of planar rectangles
uses only the individual germs, up to ambient null events. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Critical Scaling Filter MeasureTheory Transport Strong Set
open NonGaussian (betaChi)
open Footprint (planeLift patchGerm completed completed_le le_completed small)
open Local (rectangle neighborhood)
open Strong.Magnetic (info info_le)
open scoped Topology RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

theorem compact_rectangle (u v : ℂ) : IsCompact (rectangle u v) := by
  let f := fun p : QFTInfra.Foundation.Point 2 => (p 1 : ℂ) + (p 2 : ℂ) * Complex.I
  have hf : Continuous f := by unfold f; fun_prop
  have he : f ∘ planeLift = id := by
    funext y
    simp [f,planeLift]
  have hc : IsCompact (planeLift '' rectangle u v) := by
    rw [Local.image_rectangle]
    exact isCompact_Icc
  have hi := hc.image hf
  rw [image_image] at hi
  change IsCompact ((f ∘ planeLift) '' rectangle u v) at hi
  simpa only [he,image_id] using hi

theorem shifted_germ {u v : ℂ} (hre : u.re ≤ v.re) (him : u.im ≤ v.im) (N : ℕ) :
    (⨅ n, info (neighborhood u v (n+N))) =
      Separation.Boundary.germ (planeLift '' rectangle u v) := by
  rw [Separation.Boundary.germ_eq _ (fun n : ℕ => Local.width_pos (n+N))
    (Local.width_tendsto.comp (tendsto_add_atTop_nat N))]
  exact iInf_congr fun n => congrArg info (Local.neighborhood_eq hre him (n+N))

variable {I : Type} [Fintype I] {u v : I → ℂ}
    (hre : ∀ b, (u b).re ≤ (v b).re) (him : ∀ b, (u b).im ≤ (v b).im)
    (hd : Pairwise fun b c => Disjoint (rectangle (u b) (v b)) (rectangle (u c) (v c)))

include r hν hS ha hre him hd

theorem separate_rectangles {P : MeasurableSpace (Field 2)} (hp : P ≤ Footprint.ambient)
    (hr : ∀ i, patchGerm μ (rectangle (u i) (v i)) ≤ P) :
    Separation.Boundary.germ (planeLift '' Local.Union.patch u v) ≤ completed μ P := by
  obtain ⟨N,hsep⟩ := Local.Union.exists_disjoint hre him hd
  let W := fun i n => neighborhood (u i) (v i) (n+N)
  have hi : ∀ i, (⨅ n, info (W i n)) ≤ completed μ P := by
    intro i
    unfold W
    rw [shifted_germ (hre i) (him i) N]
    exact (le_completed ((Separation.Boundary.germ_le zero_lt_one).trans
      (info_le _))).trans ((hr i).trans (le_completed hp))
  have ht := separate r hS hν ha (W := W)
    (fun i n => Local.neighborhood_rectangular (hre i) (him i) _)
    (fun i _ _ h => Local.neighborhood_antitone _ _ (Nat.add_le_add_right h N))
    (hsep 0) hi Finset.univ
  rw [Local.Union.germ_eq hre him N]
  simpa only [part,W,Finset.mem_univ,iUnion_true] using ht

theorem separate_reading {P : MeasurableSpace (Field 2)} (hp : P ≤ Footprint.ambient)
    (hr : ∀ i, patchGerm μ (rectangle (u i) (v i)) ≤ P) :
    let _ : MeasurableSpace (Field 2) := Footprint.ambient
    lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' Local.Union.patch u v)) 2 μ.toMeasure ≤
      lpMeas ℝ ℝ P 2 μ.toMeasure := by
  let _ : MeasurableSpace (Field 2) := Footprint.ambient
  intro _ x hx
  have hmem := UniqueCFT.Entropy.Kosaki.lpMeas_mono μ.toMeasure
    (separate_rectangles r hν hS ha hre him hd hp hr) hx
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (Footprint.Approximation.read_completed ((Lp.memLp x).integrable one_le_two) hp
      (mem_lpMeas_iff_aestronglyMeasurable.mp hmem))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
