module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Across
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Replay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Plane

/-! Build a planar experiment from true local insertions and
two-copy magnetic laws. Neither angular charge label is required as
input. Only the individual upper and lower comparisons are imposed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {H R : ι → Set Site} {h : Realizes ν S p u Q}
open QFTInfra.Foundation Recovery.Smooth
open Recovery (location)
open StatisticalMechanics.Stiffness.Markov (lower upper)

variable {Γ : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {A : ι → Finset Site} {c : Cut l A}
  {P Z : ι → Γ → Pair} {χ : Γ} {a : ι → Fin 3} {m : ι → ℤ}
  {G E T : ι → Set Site} {K : ι → Finset Site} {w : ProbabilityMeasure Γ}
  {U : Set (Point 2)} {b : (Exterior.Window U → ℝ) → Γ}

theorem Plane.of_replay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop)
    (hu : ∀ x ∈ U, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t)
    (hs : ∀ᶠ i in l, location (Window.mesh h (j i)) ⁻¹' U ⊆ c.D i)
    (hb : Measurable b) (hd : Surface h l j t (b ∘ Exterior.record U) c.B)
    (hc : Calibrated h l j t c.H c.R)
    (hg : ∀ i, G i ⊆ E i) (he : ∀ i, c.W i ⊆ E i)
    (hm : ∀ i, G i ∩ c.W i = c.H i)
    (hp : Opposite l a m Z) (hw : ∀ k, 0 < w.toMeasure.real {k})
    (hk : ∀ k, ∀ᶠ i in l, DependsOn (Z i k).source (K i : Set Site))
    (ht : ∀ᶠ i in l, E i ⊆ (K i : Set Site) ∪ G i ∧ (rim (K i) : Set Site) ⊆ G i ∧
      c.J i ⊆ (K i : Set Site) ∧ InteriorTable K E i ⊆ T i)
    (hx : ∀ᶠ i in l, Division (lower (a i) (m i)) (upper (a i) (m i)) (T i) (G i) (c.J i))
    (h₁ : Mutual l (fun i => T i ∩ lower (a i) (m i))
      (fun i => mix w (inserted Z i)) (fun i => replaced (G i) (c.J i)))
    (h₂ : Mutual l (fun i => T i ∩ upper (a i) (m i))
      (fun i => mix w (inserted Z i)) (fun i => replaced (G i) (c.J i)))
    (hr : Replay h l j (windows hu) G (inserted Z) b)
    (hD : ∀ k, Dominates l c.D (fun _ => vacuum) (fun i => (inserted Z i k).toMeasure))
    (hV : ∀ k, Dominates l c.W (fun i => (fieldMeasure (P i k)).toMeasure)
      (fun i => (inserted Z i k).toMeasure))
    (hχ : Dominates l c.W (fun i => (inserted Z i χ).toMeasure)
      (fun i => (fieldMeasure (P i χ)).toMeasure))
    (hl : Dominates l c.D (fun _ => vacuum) (fun i => (fieldMeasure (P i χ)).toMeasure))
    (hR : Dominates l c.R (fun _ => vacuum) (fun i => (fieldMeasure (P i χ)).toMeasure)) :
    Nonempty (Plane h j t c P χ) := by
  have hq := hp.expand hj hw hk ht hx h₁ h₂
  obtain ⟨d,hd',hh,hf⟩ := hr.labels hb hν hS hj hp.zero hg hw hq.2
  have hz : Dominates l E (fun i => (inserted Z i 0).toMeasure) (fun _ => vacuum) := by
    intro ε hε
    exact ⟨ε,hε,.of_forall fun i X _ _ hi => by simpa only [hp.zero i] using hi⟩
  exact ⟨⟨U,hu,hs,b,hb,hd,hc,G,E,hg,he,hm,d,hd',hh,inserted Z,w,hw 0,hw χ,hf,
    hq.1,hq.2,hz,hD,hV,hχ,hl,hR⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
