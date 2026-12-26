module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Shape.Diagonal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center.Plain

/-! Label a tuple by its exceptional positions. Within a fixed label the weighted
table is a bounded diagonal multiple of the projected rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far

open Finset MeasureTheory

variable {Ω J : Type} [Fintype J] [DecidableEq J] {D : Finset Site}
  {A C q : ℝ} {L R r : ℕ} {p : ℤ} {X : J → Finset Site}

/-- Positions on the far side of the cutoff. -/
def label (D : Finset Site) (A : ℝ) (R r : ℕ) (p : ℤ) (x : J → ↥D) : Finset J :=
  univ.filter fun a => (x a).val ∈ outer D A R r p

def layer (D : Finset Site) (A : ℝ) (R r : ℕ) (p : ℤ) (X : J → Finset Site)
    (T : Finset J) (a : J) : Finset Site :=
  X a ∩ portion D A R r p T a

def weighted (D : Finset Site) (A : ℝ) (L R r : ℕ) (p : ℤ) (X : J → Finset Site)
    (Z : (J → Site) → Ω → ℝ) (x : J → ↥D) (σ : Ω) : ℝ :=
  factor A L R r p x * restrict D X Z x σ

def diagonal (D : Finset Site) (A : ℝ) (L R r : ℕ) (p : ℤ) (T : Finset J)
    (x : J → ↥D) : ℝ :=
  if label D A R r p x = T then factor A L R r p x else 0

theorem diag_bound (hc : Absorbs D A C L R r p) (hj : Fintype.card J ≤ r)
    (T : Finset J) (x : J → ↥D) :
    diagonal D A L R r p T x ^ 2 ≤ allowance r T.card C := by
  unfold diagonal
  split_ifs with he
  · exact hc J hj T x fun a ha => (mem_filter.mp (he ▸ ha : a ∈ label D A R r p x)).2
  · rw [zero_pow two_ne_zero]; exact allowance_nonneg

theorem label_eq {x : J → ↥D} {T : Finset J} (hx : label D A R r p x = T)
    (ha : ∀ a, X a ⊆ ahead D A R r p) :
    (∀ a, (x a).val ∈ X a) ↔ ∀ a, (x a).val ∈ layer D A R r p X T a := by
  refine ⟨fun h a => mem_inter.mpr ⟨h a,?_⟩,fun h a => (mem_inter.mp (h a)).1⟩
  unfold portion
  have he : a ∈ T ↔ (x a).val ∈ outer D A R r p := by rw [← hx]; simp [label]
  split_ifs with h₁
  · exact he.mp h₁
  · by_contra hn
    exact h₁ (he.mpr (mem_sdiff.mpr ⟨ha _ (h _),hn⟩))

theorem label_entry (ha : ∀ a, X a ⊆ ahead D A R r p) (T : Finset J)
    (Z : (J → Site) → Ω → ℝ) (x : J → ↥D) (σ : Ω) :
    (if label D A R r p x = T then weighted D A L R r p X Z x σ else 0) =
      diagonal D A L R r p T x * restrict D (layer D A R r p X T) Z x σ := by
  by_cases he : label D A R r p x = T
  · rw [diagonal,ite_eq_left he,ite_eq_left he,weighted]
    simp only [restrict,clip,label_eq he ha]
  · rw [diagonal,ite_eq_right he,ite_eq_right he,zero_mul]

theorem block [MeasurableSpace Ω] {μ : Measure Ω} {F : (Ω → ℝ) → ℝ}
    (hF : Positive μ F) (hq : 1 < q) (hc : Absorbs D A C L R r p)
    (hj : Fintype.card J ≤ r) (ha : ∀ a, X a ⊆ ahead D A R r p) (T : Finset J)
    (Z : (J → Site) → Ω → ℝ) :
    Schatten.norm q (Schatten.rowPart (label D A R r p) T
      (Schatten.columnPart (label D A R r p) T (gram F (weighted D A L R r p X Z)))) ≤
      allowance r T.card C *
        Schatten.norm q (gram F (restrict D (layer D A R r p X T) Z)) := by
  rw [part_gram hF _ _ _ _ _ (label_entry ha T Z)]
  exact sandwich hq allowance_nonneg (diag_bound hc hj T) _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far
end
