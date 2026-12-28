module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Fraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Quantize

/-! Approximate a bounded reading by a fixed score selected by
a finite report. An unrestricted distant factor can be quantized,
while a strongly magnetic factor can be moved off the vacuum by
marginal absolute continuity. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : I → Annulus t} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}

def Approximable (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (g : I → Annulus t)
    (B : ι → Set Site) (ρ : ι → Measure Spin) (X : ι → Reading) : Prop :=
  ∀ ε > (0:ℝ), ∃ m, Piecewise h l j g B m ∧ ∀ᶠ i in l, loss (ρ i) (X i) (m i) < ε

def MagneticFactor (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (g : I → Annulus t)
    (X : ι → Reading) : Prop :=
  ∀ ε > (0:ℝ), ∃ F : Decision I, ∀ᶠ i in l, loss vacuum (X i) ((F.pull g).lattice h (j i)) < ε

theorem MagneticFactor.approximable (hm : MagneticFactor h l j g X) (hS : IsRawField S)
    (hx : ∀ i, Valid (X i)) (hd : ∀ᶠ i in l, DependsOn (X i) (L i))
    (hs : Supported h l j L g) (ht : Dominates l L (fun _ => vacuum) ρ) :
    Approximable h l j g B ρ X := by
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := ht _ hε
  obtain ⟨F,hf⟩ := hm _ hδ
  have hp : Piecewise h l j g B (fun i => (F.pull g).lattice h (j i)) :=
    .mk (fun _ _ => ()) (fun _ => F) (fun _ => measurable_const)
      (.of_forall fun _ _ _ _ => rfl)
  refine ⟨_,hp,?_⟩
  filter_upwards [he,hf,hd,hs.decision F] with i hi hi' hu hv
  exact hi _ ((hx i).gap (lattice_valid h hS _ _)) (gap_on hu hv) hi'

variable [∀ i, IsProbabilityMeasure (ρ i)]

theorem Approximable.remote (hy : ∀ i, Valid (Y i))
    (hb : ∀ᶠ i in l, DependsOn (Y i) (B i)) :
    Approximable h l j g B ρ Y := by
  intro ε hε
  obtain ⟨n,r,f,hr,hf,he⟩ := quantize (half_pos hε)
  let q := fun i => r ∘ Y i
  let F : Fin n → Decision I := fun a =>
    ⟨0,Fin.elim0,⟨fun _ => f a,continuous_const⟩,fun _ => hf a⟩
  have hq (i) : Measurable (q i) := hr.comp (hy i).1
  have hd : ∀ᶠ i in l, DependsOn (q i) (B i) :=
    hb.mono fun _ hi _ _ hs => congrArg r (hi hs)
  refine ⟨_,Piecewise.mk q F hq hd,.of_forall fun i => ?_⟩
  have hv : Valid (fun σ => f (q i σ)) :=
    ⟨(measurable_of_countable f).comp (hq i),fun _ => hf _⟩
  have hh := integral_mono (((hy i).gap hv).int (ρ i)) (integrable_const (ε/2))
    (fun σ => (he _ ((hy i).2 σ)).le)
  rw [integral_const,probReal_univ,one_smul] at hh
  exact hh.trans_lt (half_lt_self hε)

private theorem product_loss {μ : Measure Spin} [IsFiniteMeasure μ] {f g x y : Reading}
    (hf : Valid f) (hg : Valid g) (hx : Valid x) (hy : Valid y) :
    loss μ (fun σ => f σ * x σ) (fun σ => g σ * y σ) ≤ loss μ f g + loss μ x y := by
  have ha := (hf.gap hg).int μ
  have hb := (hx.gap hy).int μ
  rw [loss,loss,loss,← integral_add ha hb]
  refine integral_mono (((hf.mul hx).gap (hg.mul hy)).int μ) (ha.add hb) fun σ => ?_
  change |f σ*x σ-g σ*y σ| ≤ |f σ-g σ|+|x σ-y σ|
  refine (abs_sub_le _ (g σ*x σ) _).trans (add_le_add ?_ ?_)
  · rw [← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx.abs σ)
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hg.abs σ)

theorem Approximable.mul (hm : Approximable h l j g B ρ X) (hn : Approximable h l j g B ρ Y)
    (hS : IsRawField S) (hx : ∀ i, Valid (X i)) (hy : ∀ i, Valid (Y i)) :
    Approximable h l j g B ρ (fun i σ => X i σ * Y i σ) := by
  intro ε hε
  obtain ⟨m,hm,he⟩ := hm _ (half_pos hε)
  obtain ⟨n,hn,hf⟩ := hn _ (half_pos hε)
  refine ⟨_,hm.mul hn,?_⟩
  filter_upwards [he,hf] with i hi hi'
  exact (product_loss (hx i) (hm.valid hS i) (hy i) (hn.valid hS i)).trans_lt
    ((add_lt_add hi hi').trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
