module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Borel

/-! Evaluate the full cut expansion at a measured visit. A single lower
bound on the innermost lattice radius suffices for all the finitely
supported inner columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Critical Network Diagram Eliminate
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (Word)
open Finset
open scoped Classical
open Filter MeasureTheory NonGaussian Stress.Fixed
open Equator.Rigid (axialUnit)
open Stress.Fixed.Construction.ContactGrid (spinWord)
open Network.Eliminate.Wall (Test Outer)

variable {s : Shape} {κ : Type} [Fintype κ] {a b u v : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {R : Spacing} {T A : ℝ} {B : ℕ} {x : Data s}
    {Q : FieldLaw 2} {Δ z : ℝ} [FiniteDimensional ℝ (low Q Δ z)]
    (e : OrthonormalBasis κ ℝ (low Q Δ z)) (c : κ → Label a b →₀ ℝ)
    (d : κ → Label u v →₀ ℝ)

namespace Lattice

def inverseAt (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) : Key s κ → ℝ
  | (i,j,k,l) =>
    let r := wall R T B x i j
    gate e ν (inside hν R c r) (outside hν R Δ d r) k l

def actual (R : Spacing) (T A : ℝ) (B : ℕ) (x : Data s) : ℝ :=
  closed ν (field hν R T B x) (inverseAt hν e c d R T B x)
    ((scheme Δ c d s).program A B x)

theorem realizes (h : ∀ i : Chain s, ∀ j < s.2.2 i+1, Covered R c (wall R T B x i j)) :
    Realizes hν e (inside hν R c) (outside hν R Δ d) R T B x
      (field hν R T B x) (inverseAt hν e c d R T B x) (scheme Δ c d s) := by
  refine ⟨field_bounded hν R T B x,fun i σ => rfl,fun i j hj => ?_⟩
  exact ⟨inside_eq hν R T B x Δ c d i j (h i j hj) _,
    outside_eq hν R T B x Δ c d i j _,fun k l => rfl⟩

theorem actual_eq (hx : Tree.Fits R T A B x)
    (h : ∀ i : Chain s, ∀ j < s.2.2 i+1, Covered R c (wall R T B x i j)) :
    actual hν e c d R T A B x =
      Tree.read hν e (inside hν R c) (outside hν R Δ d) R T A B x := by
  rw [Tree.read_eq hν e _ _ hx]
  exact value hν e _ _ hx (realizes hν e c d h)

variable {l : Filter ℕ} {s₀ ℓ : ℝ} {w J : ℕ → ℝ}

/-- The inner-column support condition and the clearance of the boxes
hold simultaneously over the retained drawings. -/
theorem window (hw : Meet.PositiveScale l w) (hc : Common l w J) (hl : l ≤ atTop)
    (hℓ : 0 < ℓ) (hA : 32 ≤ A) (hB : A^2 < (B:ℝ)) (hR : R.val ≤ 1)
    (hRA : 2 ≤ R.val * A) (hb : b < R.val) (L : ℝ) :
    ∀ᶠ n in l, ∀ {s : Shape} (x : Data s), Valid A B x →
      Tree.Within B (L * Meet.Weight.actual w J n) x →
      Tree.Fits R (time s₀ ℓ n) A B x ∧
        ∀ i : Chain s, ∀ j < s.2.2 i+1, Covered R c (wall R (time s₀ ℓ n) B x i j) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (covered R c hb)
  have hB' : 0 < B := Nat.cast_pos.mp ((sq_nonneg A).trans_lt hB)
  have ht := ((Real.tendsto_exp_atTop.comp (Word.Wall.depth_time hw hc hl s₀ hℓ L)).const_mul_atTop
    R.property).eventually_ge_atTop ((max 8 M : ℕ) : ℝ)
  filter_upwards [ht] with n hn s x hx h'
  have he (i : Branch s) : max 8 M ≤ Tree.entry R (time s₀ ℓ n) B x i :=
    Word.Wall.radius_ge hn (h' i).1
  refine ⟨⟨hA,hB,hR,hRA,fun i => (le_max_left _ _).trans (he i),hx⟩,fun i j _ => ?_⟩
  exact hM _ (((le_max_right _ _).trans (he (.inr i))).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hB')))

theorem labels (hw : Meet.PositiveScale l w) (hc : Common l w J) (hl : l ≤ atTop)
    (hℓ : 0 < ℓ) (hA : 32 ≤ A) (hB : A^2 < (B:ℝ)) (hR : R.val ≤ 1)
    (hRA : 2 ≤ R.val * A) (hb : b < R.val)
    (Φ : Flow.Frame κ) (hΦ : Φ.protect = A) (hΦ' : Φ.ratio.val = (B:ℝ)) :
    ∀ᶠ n in l, ∀ t : Φ.Tone, Φ.size t ≤ Meet.Weight.threshold w J n →
      actual hν e c d R (time s₀ ℓ n) A B (Tree.drawing t.val.val) =
        Tree.atTone hν e (inside hν R c) (outside hν R Δ d) R (time s₀ ℓ n) A B Φ t := by
  have hp := window c (s₀ := s₀) hw hc hl hℓ hA hB hR hRA hb (Tree.scope Φ)
  have ha := (Meet.Weight.separation hw hc.nonneg hc.room).2.1.bound one_pos
  filter_upwards [hp,ha] with n hn hi t ht
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hi
  have hs := ht.trans ((le_abs_self _).trans hi)
  obtain ⟨hf,hh⟩ := hn _ (Tree.valid_tone hA hB Φ hΦ hΦ' t) (Tree.drawing_within hΦ' t hs)
  exact actual_eq hν e c d hf hh

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
