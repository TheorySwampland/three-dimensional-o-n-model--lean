module

public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Local
public import ONModel3D.StatisticalMechanics.Susceptibility.Chess.Position

/-! Track a disjoint family of copies inside a rectangle. Its product
depends only on the rectangle, hence belongs to the half-space when the
width in the chosen coordinate is at most one half of the side length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Chess

open MeasureTheory PhaseDiagram PhaseDiagram.Periodic StatMech.FrontierA
open Board (Piece value average)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {k R m : ℕ} {w : Fin 3 → ℕ} {d : Fin 3}
  {ι : Type}

def Fits (w : Fin 3 → ℕ) (F : ι → Piece k R) : Prop :=
  ∀ a, ∀ x ∈ (F a).sites, Within w x

def Separate (F : ι → Piece k R) : Prop :=
  ∀ a b, a ≠ b → Disjoint (F a).sites (F b).sites

variable [Fintype ι]

def product (β : ℝ) (i j : Fin N) (F : ι → Piece k R) (σ : Config N k) : ℝ :=
  ∏ a, value β i j (F a) σ

def mean (β : ℝ) (i j : Fin N) (F : ι → Piece k R) : ℝ :=
  ∫ σ, product β i j F σ ∂(torusLaw N β (dyadicProjection k)).toMeasure

theorem continuous_product (β : ℝ) (i j : Fin N) (F : ι → Piece k R) :
    Continuous (product β i j F) :=
  continuous_finsetProd _ fun a _ => Board.continuous_value β i j (F a)

theorem depends_product (β : ℝ) (i j : Fin N) {F : ι → Piece k R}
    (hF : Fits w F) (hw : w d ≤ 2^(k+1)) :
    DependsOn (product β i j F) {x | isingTorusInLowerHalf d x} := by
  intro σ τ he
  refine Finset.prod_congr rfl fun a _ => Board.depends_value β i j (F a) ?_
  exact fun x hx => he _ (lower hw (hF a x hx))

theorem mean_square_le (hβ : 0 ≤ β) (i j : Fin N) {F : ι → Piece k R}
    (hF : Fits w F) (hw : w d ≤ 2^(k+1)) :
    (mean β i j F)^2 ≤ ∫ σ, product β i j F σ * product β i j F (σ ∘ isingTorusReflectSite d)
      ∂(torusLaw N β (dyadicProjection k)).toMeasure :=
  square_le hβ d _ (continuous_product _ _ _ _) (depends_product β i j hF hw)

/-- A lower bound achieved with m disjoint pieces in a rectangle of widths w. -/
def Attained (β : ℝ) (i j : Fin N) (P : Piece k R) (w : Fin 3 → ℕ) (m : ℕ) : Prop :=
  ∃ F : Fin m → Piece k R, Separate F ∧ Fits w F ∧ (average β i j P)^m ≤ mean β i j F

theorem attained_of_equiv {P : Piece k R} (e : Fin m ≃ ι) (F : ι → Piece k R)
    (hs : Separate F) (hf : Fits w F) (ha : (average β i j P)^m ≤ mean β i j F) :
    Attained β i j P w m := by
  refine ⟨F ∘ e, fun a b hab => hs _ _ (e.injective.ne hab), fun a => hf (e a), ha.trans_eq ?_⟩
  have he : product β i j (F ∘ e) = product β i j F :=
    funext fun σ => e.prod_comp (fun b => value β i j (F b) σ)
  rw [mean, mean, he]

theorem initial (β : ℝ) (i j : Fin N) (P : Piece k R) (hin : Board.Inside P) :
    Attained β i j P (fun _ => 4*R) 1 := by
  refine ⟨fun _ => P, fun a b hab => False.elim (hab (Subsingleton.elim a b)),
    fun _ => hin, ?_⟩
  simp only [pow_one, mean, product, Fintype.prod_unique, Board.average, le_refl]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Chess
end
