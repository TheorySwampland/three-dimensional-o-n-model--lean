module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Nested

/-! Recover the prediction from thin retained angles using larger
conditioning regions. Only their predictions are compared with a
magnetic test. The common discrete approximation is allowed to change
with the tolerance and the test. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι I : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ} {H R : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t}

def Surrounds (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (H R : ι → Set Site) (g : I → Annulus t) : Prop :=
  ∀ F : Decision (Annulus t), ∀ ε > (0:ℝ),
    ∃ (D : ι → Set Site) (G : Decision I) (n : ℕ) (b : (I → ℝ) → Fin n) (f : Fin n → ℝ),
      Measurable b ∧ (∀ k, f k ∈ Set.Icc (0:ℝ) 1) ∧
      Access h l j H g b ∧ Localized h l j R g b ∧
      (∫ x, |f (b x) - G.read x| ∂record g Q) < ε ∧
      ∀ᶠ i in l, H i ⊆ D i ∧
        loss vacuum (predictOld (D i) (F.lattice h (j i))) ((G.pull g).lattice h (j i)) < ε

theorem Surrounds.recovers (hs : Surrounds h l j H R g)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop) :
    Recovers h l j t H R := by
  intro F ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨D,G,n,b,f,hb,hf,ha,hd,he,ht⟩ := hs F _ hp
  obtain ⟨L,hl,hL⟩ := ha.table hb hν hS hj
  have hm := hL.tight.code hL.observed hS (hL.localized hν hS hj hd) hf
  obtain ⟨A,hA⟩ := hm _ hp
  refine ⟨A,?_⟩
  filter_upwards [ht,(hL.distance hS hf G).eventually_lt_const he,hA] with i hi hi' hu
  have hx := lattice_valid h hS F (j i)
  have hy : Valid (f ∘ L i) :=
    ⟨(measurable_of_countable f).comp (hL.observed i),fun _ => hf _⟩
  have hw : DependsOn (f ∘ L i) (H i) := fun _ _ h' => congrArg f (hl i h')
  have hG := lattice_valid h hS (G.pull g) (j i)
  have hc := (nested_loss hi.1 hx hy hw).trans
    (triangle (predictOld_valid _ hx) hG hy)
  rw [loss_symm _ ((G.pull g).lattice h (j i)) (f ∘ L i)] at hc
  refine ⟨hu.1,(triangle (predictOld_valid _ hx) hy (lattice_valid h hS A (j i))).trans_lt ?_⟩
  linarith only [hu.2,hc,hi.2,hi']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
