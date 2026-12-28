module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Moment

/-! Ordinary magnetic polynomials. The same finite family can be evaluated
on the field before or after moving its compactly supported windows.
No separation condition is needed for the ordinary moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

/-- A magnetic product with its original scalar labels. -/
structure Block where
  n : ℕ
  l : Fin n → Fin 2
  f : Fin n → RealTest

def Word.block (w : Word) : Block := ⟨w.n, w.l, w.f⟩

namespace Block

def tests (a : Block) : Fin a.n → SpinTest 2 := fun i => componentTest (a.l i) (a.f i)

def value (a : Block) (φ : Field 2) : ℝ := ∏ i, φ (a.tests i)

def compact (a : Block) : Prop := ∀ i, HasCompactSupport ⇑(a.f i)

def off (a : Block) : Prop := ∀ i, (0 : Point 2) ∉ tsupport ⇑(a.f i)

def join (a b : Block) : Block :=
  ⟨a.n + b.n, Fin.append a.l b.l, Fin.append a.f b.f⟩

def map (T : RealTest → RealTest) (a : Block) : Block :=
  ⟨a.n, a.l, T ∘ a.f⟩

theorem value_join (a b : Block) (φ : Field 2) :
    (a.join b).value φ = a.value φ * b.value φ := by
  refine (Fin.prod_univ_add (a := a.n) (b := b.n) (fun i => φ ((a.join b).tests i))).trans ?_
  simp only [value, tests, join, Fin.append_left, Fin.append_right]

theorem value_integrable (h : WardMoments μ) (a : Block) :
    Integrable a.value μ.toMeasure := h a.n a.tests

theorem compact_join {a b : Block} (ha : a.compact) (hb : b.compact) :
    (a.join b).compact := by
  intro i
  change Fin (a.n+b.n) at i
  cases i using Fin.addCases with
  | left i => simpa only [join, Fin.append_left] using ha i
  | right i => simpa only [join, Fin.append_right] using hb i

theorem off_join {a b : Block} (ha : a.off) (hb : b.off) : (a.join b).off := by
  intro i
  change Fin (a.n+b.n) at i
  cases i using Fin.addCases with
  | left i => simpa only [join, Fin.append_left] using ha i
  | right i => simpa only [join, Fin.append_right] using hb i

theorem map_join (T : RealTest → RealTest) (a b : Block) :
    (a.join b).map T = (a.map T).join (b.map T) := by
  simp only [join, map, Insertion.Radial.map_append]

theorem tests_compact {a : Block} (ha : a.compact) (i : Fin a.n) :
    HasCompactSupport ⇑(a.tests i) :=
  (ha i).comp_left (g := fun x : ℝ => x • EuclideanSpace.single (a.l i) (1:ℝ)) (zero_smul _ _)

theorem tests_off {a : Block} (ha : a.off) (i : Fin a.n) :
    (0 : Point 2) ∉ tsupport ⇑(a.tests i) :=
  fun h => ha i (tsupport_comp_subset
    (g := fun x : ℝ => x • EuclideanSpace.single (a.l i) (1:ℝ)) (zero_smul _ _) (a.f i) h)

end Block

theorem Word.compact (a : Word) : a.block.compact := a.valid.compact

theorem Word.off (a : Word) : a.block.off :=
  fun i hi => (a.valid.inside i 0 hi).1 rfl

/-- A signed finite combination of magnetic products of differing orders. -/
structure Table (ι : Type) where
  term : ι → Block
  coeff : ι → ℝ

namespace Table

def ofWords (w : ι → Word) (c : ι → ℝ) : Table ι :=
  ⟨fun i => (w i).block, c⟩

def value [Fintype ι] (A : Table ι) (φ : Field 2) : ℝ :=
  ∑ i, A.coeff i * (A.term i).value φ

def compact (A : Table ι) : Prop := ∀ i, (A.term i).compact

def off (A : Table ι) : Prop := ∀ i, (A.term i).off

def join (A : Table ι) (B : Table κ) : Table (ι × κ) :=
  ⟨fun t => (A.term t.1).join (B.term t.2), fun t => A.coeff t.1 * B.coeff t.2⟩

def map (T : RealTest → RealTest) (A : Table ι) : Table ι :=
  ⟨fun i => (A.term i).map T, A.coeff⟩

def mul (A : Table ι) (r : ℝ) : Table ι := ⟨A.term, fun i => r * A.coeff i⟩

theorem ofWords_compact (w : ι → Word) (c : ι → ℝ) : (ofWords w c).compact :=
  fun i => (w i).compact

theorem ofWords_off (w : ι → Word) (c : ι → ℝ) : (ofWords w c).off :=
  fun i => (w i).off

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
