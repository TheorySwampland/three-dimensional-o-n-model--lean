module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Experiment

/-! A fixed configuration of layers and slots in the quantifiers of MirrorMoment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open MeasureTheory
open Table.Partition (Series)

/-- All deterministic data of a mirror moment with `B` layers and `f` fine labels. -/
structure Layout (B f : ℕ) where
  p : ℤ
  o : Fin B → Site
  S : Fin B → Finset Site
  w : Fin B → ℕ
  d : Fin B → ℕ
  E : Fin B → Site → Site → ℝ
  a : ℤ → ℝ
  T : Finset (Fin f)
  l : Fin f → Fin B
  c : Fin f → ℕ
  u : Fin f → Site
  V : Fin f → Finset Site
  H : Fin f → Site → Site → ℝ

namespace Layout

variable {B f n : ℕ} (A : Layout B f)

/-- The four hypotheses of the mirror interface on a fixed configuration. -/
structure Good (g W R k K : ℕ) (ε b : ℝ) : Prop where
  layers : Layers A.p g W R k ε b A.o A.S A.w A.d A.E
  shift : Shift K b A.a
  ordinary : ∀ e ∉ A.T, High (A.u e) (A.c e) k b (A.H e) ∧ A.c e ≤ A.d (A.l e) ∧
    A.V e ⊆ A.S (A.l e) ∧ ∀ x ∈ A.V e, cell (A.u e) (A.c e) x ⊆ A.V e
  exceptional : ∀ e ∈ A.T, Local (A.u e) (A.c e) b (A.H e) ∧ (A.c e : ℝ) ≤ b * W ∧
    A.V e ⊆ front₀ A.p g R R ∧ ∀ x ∈ A.V e, cell (A.u e) (A.c e) x ⊆ A.V e

/-- Local data after the two copies of each fine row have been contracted. -/
def gram (e : Fin f) : Site → Site → ℝ := rowGram (A.u e) (A.c e) (A.H e)

def domain (K : ℕ) (r : Fin n → Fin B) : Tag f n → Finset Mark :=
  choices K A.V (A.S ∘ r)

def coeff (r : Fin n → Fin B) : Tag f n → Mark → ℝ :=
  weight A.gram (A.E ∘ r) A.a

/-- Exceptional fine labels, viewed as a subset of all labels. -/
def except (n : ℕ) : Finset (Tag f n) := A.T.map .inl

theorem except_card (n : ℕ) : #(A.except n) = #A.T := card_map _

variable {N : ℕ+}

/-- The term with fixed coarse depths. -/
def draw (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R K : ℕ)
    (r : Fin n → Fin B) : SpinConfiguration N → ℝ :=
  experiment i j ν R A.p (A.w ∘ r) (A.domain K r) (A.coeff r)

/-- The connected contribution for fixed coarse depths. -/
def block (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R K : ℕ)
    (r : Fin n → Fin B) : Series (Tag f n) ℝ :=
  contribution i j ν R A.p (A.w ∘ r) (A.domain K r) (A.coeff r)

/-- The signed moment to be bounded. -/
def value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R K n : ℕ) : ℝ :=
  ∫ σ, paired i j ν R A.p A.V A.u A.c A.H σ *
    overlap i j ν R K A.p A.S A.w A.E A.a σ ^ n ∂ν.toMeasure

variable {A} {g W R k K : ℕ} {ε b : ℝ}

theorem Good.row (h : A.Good g W R k K ε b) (e : Fin f) :
    Local (A.u e) (A.c e) b (A.H e) := by
  by_cases he : e ∈ A.T
  · exact (h.exceptional e he).1
  · exact (h.ordinary e he).1.toLocal

theorem Good.full (h : A.Good g W R k K ε b) (e : Fin f) (x : Site) (hx : x ∈ A.V e) :
    cell (A.u e) (A.c e) x ⊆ A.V e := by
  by_cases he : e ∈ A.T
  · exact (h.exceptional e he).2.2.2 x hx
  · exact (h.ordinary e he).2.2.2 x hx

theorem Good.gram (h : A.Good g W R k K ε b) (e : Fin f) :
    Local (A.u e) (A.c e) ((2+b)*b) (A.gram e) := (h.row e).gram

theorem Good.high (h : A.Good g W R k K ε b) {e : Fin f} (he : e ∉ A.T) :
    High (A.u e) (A.c e) k ((2+b)*b) (A.gram e) := (h.ordinary e he).1.gram

end Layout

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
