module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Local.Union.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Placement

/-! Arbitrarily small separated patches in a common interior open set
suffice for the upper inclusion. Both the filter and the patches may
depend on the required accuracy. -/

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

open UniqueCFT.Entropy.Kosaki (lpMeas_mono lpMeas_iInf)

def pieces (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (V : Set ℂ) (δ : ℝ) : Set (Lp ℝ 2 μ.toMeasure) :=
  {y | ∃ (I : Type) (_ : Finite I) (u v : I → ℂ),
    (∀ i, (u i).re ≤ (v i).re) ∧ (∀ i, (u i).im ≤ (v i).im) ∧
    (Pairwise fun i j => Disjoint (rectangle (u i) (v i)) (rectangle (u j) (v j))) ∧
    (∀ i, rectangle (u i) (v i) ⊆ V) ∧
    (∀ i, Metric.diam (rectangle (u i) (v i)) < δ) ∧
    ∃ (l : Filter ℕ) (_ : l.NeBot) (_ : l ≤ atTop)
       (e : ℕ → ℝ) (A : ℕ → Set Site) (C : ℝ) (f : ℕ → Lp ℝ 2 ρ),
      Tendsto e l (𝓝 0) ∧
      (∀ᶠ n in l, ∀ x ∈ A n, ∃ z ∈ Local.Union.patch u v,
        dist (location (a n) x) (planeLift z) ≤ e n) ∧
      (∀ᶠ n in l, ‖f n‖ ≤ C) ∧
      (∀ᶠ n in l, f n ∈ lpMeas ℝ ℝ ((Cell.information (A n)).comap (π n)) 2 ρ) ∧
      ∀ x : Lp ℝ 2 μ.toMeasure, Tendsto (fun n => ⟪embed r.field x,f n⟫) l (𝓝 ⟪x,y⟫)}

variable {V E : Set ℂ} {δ : ℝ} {y : Lp ℝ 2 μ.toMeasure}
include hν hS ha hl hn

theorem pieces_small (hy : y ∈ pieces r V δ) :
    y ∈ lpMeas ℝ ℝ (small μ V δ) 2 μ.toMeasure := by
  classical
  obtain ⟨I,hI,u,v,hre,him,hd,hV,hδ,l,hl',hk,e,A,C,f,he,hA,hb,hf,hw⟩ := hy
  let _ : Finite I := hI
  let _ : Fintype I := Fintype.ofFinite I
  let _ : l.NeBot := hl'
  exact separate_reading r hν hS ha hre him hd (Footprint.small_le μ V δ)
    (fun i => Footprint.patch_le_small (compact_rectangle _ _) (hV i) (hδ i))
    (r.rectangles_limit hν hS ha hl hn hre him hd
      (k := id) (tendsto_id.mono_left hk) he hA hb hf hw)

theorem pieces_footprint (hv : IsOpen V) (hc : IsCompact (closure V))
    (he : closure V ⊆ E) (hy : ∀ δ > 0, y ∈ closure (pieces r V δ)) :
    y ∈ lpMeas ℝ ℝ (Footprint.J μ E) 2 μ.toMeasure := by
  apply lpMeas_mono _ (Footprint.J0_le_J hv hc he)
  have hm : Antitone fun n => small μ V (Local.width n) :=
    fun _ _ h => Footprint.small_mono Subset.rfl (Local.width_antitone h)
  rw [Footprint.J0_eq_iInf μ V Local.width_pos Local.width_tendsto,
    lpMeas_iInf _ (fun _ => Footprint.small_le _ _ _) hm,Submodule.mem_iInf]
  intro n
  have hs : IsClosed (lpMeas ℝ ℝ (small μ V (Local.width n)) 2 μ.toMeasure :
      Set (Lp ℝ 2 μ.toMeasure)) := isClosed_aestronglyMeasurable (Footprint.small_le _ _ _)
  exact closure_minimal (fun _ h => pieces_small r hν hS ha hl hn h) hs (hy _ (Local.width_pos n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
