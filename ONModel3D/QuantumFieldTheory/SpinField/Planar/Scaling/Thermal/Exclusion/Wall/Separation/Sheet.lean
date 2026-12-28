module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Table

/-! A magnetic record can be read on a thin table of genuine
angles. Its representatives are required to be strongly magnetic
in the vacuum for each fixed decision. Their exact angular support
may differ from that of every smooth probe approximating them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {H R : ι → Set Site} {h : Realizes ν S p u Q}
  {I : Type*} {D : ι → Set Site}

structure Sheet (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ) (I : Type*) where
  data : ι → Spin → I → ℝ
  measurable : IsRawField S → ∀ i, Measurable (data i)
  magnetic : ∀ F : Decision I, ∀ ε > (0:ℝ), ∃ G : Decision (Annulus t), ∀ᶠ i in l,
    loss vacuum (fun σ => F.read (data i σ)) (G.lattice h (j i)) < ε

namespace Sheet

variable (g : Sheet h l j t I)

def score (F : Decision I) (i : ι) (σ : Spin) := F.read (g.data i σ)

theorem valid (hS : IsRawField S) (F : Decision I) (i : ι) : Valid (g.score F i) :=
  ⟨F.measurable.comp (g.measurable hS i),fun _ => F.bound _⟩

def On (D : ι → Set Site) :=
  ∀ k, ∀ᶠ i in l, DependsOn (fun σ => g.data i σ k) (D i)

variable {g}

theorem On.decision (hs : g.On D) (F : Decision I) :
    ∀ᶠ i in l, DependsOn (g.score F i) (D i) := by
  filter_upwards [eventually_all.mpr fun a : Fin F.count => hs (F.label a)] with i hi σ τ he
  exact congrArg F.score (funext fun a => hi a he)

def raw (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (w : I → Annulus t) :
    Sheet h l j t I where
  data i σ k := Window.normalized h (j i) σ (w k).val
  measurable hS i := Measurable.of_eval fun k =>
    (continuous_eval_const _ |>.comp
      ((lattice_scaled hS (probeUnit ν S p)).continuous _)).measurable
  magnetic F ε he := ⟨F.pull w,.of_forall fun i => by
    change loss vacuum ((F.pull w).lattice h (j i)) ((F.pull w).lattice h (j i)) < ε
    simpa [loss] using he⟩

theorem raw_on {w : I → Annulus t} (hw : Supported h l j D w) : (raw h l j w).On D := hw

end Sheet
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
