module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Quantize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Return

/-! A real magnetic predictor suffices in the two-copy bound.
Only its finite measurable quantizations are needed on the lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {H R : ι → Set Site} {h : Realizes ν S p u Q}

theorem ReplicaBound.of_real
    (ha : ∀ F : Decision (Annulus t), ∀ ε > (0:ℝ),
      ∃ (D : ι → Set Site) (X : (Annulus t → ℝ) → ℝ),
        Measurable X ∧ (∀ x, X x ∈ Set.Icc (0:ℝ) 1) ∧
        (∀ n (r : ℝ → Fin n), Measurable r →
          Access h l j H id (r ∘ X) ∧ Localized h l j R id (r ∘ X)) ∧
        ∀ᶠ i in l, H i ⊆ D i ∧ replica (D i) (F.lattice h (j i)) <
          fit (record id Q) F X + ε) :
    ReplicaBound h l j t H R := by
  intro F ε hε
  obtain ⟨D,X,hx,hx',hs,ht⟩ := ha F _ (half_pos hε)
  obtain ⟨n,r,f,hr,hf,he⟩ := quantize (show 0 < ε/8 by positivity)
  obtain ⟨h₁,h₂⟩ := hs n r hr
  refine ⟨D,n,r ∘ X,f,hr.comp hx,hf,h₁,h₂,?_⟩
  have hc := fit_close (μ := record id Q) F hx
    ((measurable_of_countable f).comp (hr.comp hx)) hx'
    (fun x => hf _) (fun x => he _ (hx' x))
  filter_upwards [ht] with i hi
  exact ⟨hi.1,hi.2.trans_le (by linarith only [hc])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
