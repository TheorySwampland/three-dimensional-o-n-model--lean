module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Fit

/-! A single upper bound on the two-copy reading suffices. It is
tested with a surrounding conditioning region, which may be chosen
anew for each fixed reading and accuracy. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {H R : ι → Set Site} {h : Realizes ν S p u Q}

def ReplicaBound (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (t : ℝ) (H R : ι → Set Site) : Prop :=
  ∀ F : Decision (Annulus t), ∀ ε > (0:ℝ),
    ∃ (D : ι → Set Site) (n : ℕ) (b : (Annulus t → ℝ) → Fin n) (f : Fin n → ℝ),
      Measurable b ∧ (∀ k, f k ∈ Set.Icc (0:ℝ) 1) ∧
      Access h l j H id b ∧ Localized h l j R id b ∧
      ∀ᶠ i in l, H i ⊆ D i ∧ replica (D i) (F.lattice h (j i)) <
        fit (record id Q) F (f ∘ b) + ε

theorem ReplicaBound.recovers (ha : ReplicaBound h l j t H R)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop) :
    Recovers h l j t H R := by
  intro F ε hε
  have hp : 0 < ε^2/16 := by positivity
  obtain ⟨D,n,b,f,hb,hf,hs,hr,ht⟩ := ha F _ hp
  obtain ⟨L,hl,hL⟩ := hs.table hb hν hS hj
  have hm := hL.tight.code hL.observed hS (hL.localized hν hS hj hr) hf
  obtain ⟨G,hG⟩ := hm _ (half_pos hε)
  have hu := (hL.fit hS f F).eventually_const_lt (sub_lt_self _ hp)
  refine ⟨G,?_⟩
  filter_upwards [ht,hu,hG] with i hi hi' hv
  have hx := lattice_valid h hS F (j i)
  have hy : Valid (f ∘ L i) :=
    ⟨(measurable_of_countable f).comp (hL.observed i),fun _ => hf _⟩
  have hw : DependsOn (f ∘ L i) (H i) := fun _ _ h' => congrArg f (hl i h')
  have he := replica_error hi.1 hx hy hw hε
  have h₁ : loss vacuum (predictOld (H i) (F.lattice h (j i))) (f ∘ L i) < ε/2 := by
    change fit (record id Q) F (f ∘ b) - ε^2/16 <
      objective (F.lattice h (j i)) (f ∘ L i) at hi'
    apply (mul_lt_mul_iff_right₀ hε).mp
    linarith only [hi.2,hi',he,hp]
  exact ⟨hv.1,(triangle (predictOld_valid _ hx) hy (lattice_valid h hS G (j i))).trans_lt
    ((add_lt_add h₁ hv.2).trans_eq (add_halves ε))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
