module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cut

/-! A local proof of the cut requirements. Both the charge and each
real predictor are given in the magnetic record, before choosing
representatives on the lattice. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {H R : ι → Set Site} {h : Realizes ν S p u Q}

def Calibrated (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (H R : ι → Set Site) : Prop :=
  ∀ F : Decision (Annulus t), ∀ ε > (0:ℝ),
    ∃ (D : ι → Set Site) (X : (Annulus t → ℝ) → ℝ),
      Measurable X ∧ (∀ x, X x ∈ Set.Icc (0:ℝ) 1) ∧
      Surface h l j t (X ∘ Annulus.read t) H ∧ Nearby h l j t R (X ∘ Annulus.read t) ∧
      ∀ᶠ i in l, H i ⊆ D i ∧ replica (D i) (F.lattice h (j i)) <
        fit (record id Q) F X + ε

theorem Calibrated.recovers (ha : Calibrated h l j t H R)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop) :
    Recovers h l j t H R := by
  refine ReplicaBound.recovers (ReplicaBound.of_real ?_) hν hS hj
  intro F ε hε
  obtain ⟨D,X,hx,hx',hs,hr,he⟩ := ha F _ hε
  refine ⟨D,X,hx,hx',fun n r hm => ?_,he⟩
  exact ⟨Surface.access (b := r ∘ X) (hs.comp hm) (hm.comp hx) hν hS hj,
    Nearby.localized (b := r ∘ X) (hr.comp hm) (hm.comp hx) hS⟩

variable {Γ : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {b : (Annulus t → ℝ) → Γ}
  {A : ι → Finset Site} {c : Cut l A}

theorem Cut.localize (ha : Surface h l j t (b ∘ Annulus.read t) c.B)
    (hd : Nearby h l j t c.D (b ∘ Annulus.read t))
    (hr : Calibrated h l j t c.H c.R)
    (hb : Measurable b) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) :
    ∃ L : ι → Spin → Γ, c.Local h j t L ∧ Table h l j id L b := by
  obtain ⟨L,hl,ht,h₁,h₂⟩ := ha.realize hd hb hν hS hj
  exact ⟨L,⟨ht.observed,hl,h₁,h₂,hr.recovers hν hS hj⟩,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
