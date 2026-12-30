module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Capacity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each selected layer has the same likelihood allowance. The local
parts satisfy a joint product bound even though the cells on a single
layer need not be mutually separated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall.Band

open Finset MeasureTheory StatisticalMechanics Prior.Volume Prior.Sheet
open Grid (labels)
open Window.Ramp.Budget (FiniteCover)
open Plane (sample)

variable {m n R w j : ℕ} {J P T : Finset Site} {c : Site} {C Q B D K A : ℝ}
    (h : Band m c R J P T)
include h

private theorem row (hs : Sparse J Q) (hc : FiniteCover C 3)
    (hb : Coefficient (Q+450) B) (sp : Spacing R n w) (hj : j < 2*n^2) :
    ∃ F : ↥(labels w (patch c R n w J j)) → Cell m B,
      (∀ i, ∀ z ∈ (F i).region, ∃ x ∈ patch c R n w J j, dist z x ≤ 33*(w:ℝ)) ∧
      Expense (sample m).toMeasure (fun x =>
        gain m J P T x - C*8^3*(n:ℝ)^3 - ∑ i, (F i).read x) (4+(1+2*Grid.count)) := by
  let s := level R w j
  have hu := sp.heights hj
  have hi : J ∪ away c s R n J ⊆ box m :=
    union_subset (h.pins.trans h.inside) (away_inside.trans ((h.shell_inside hu).trans h.inside))
  have hv : Sparse (J ∪ away c s R n J ∪ near c s R n J) (Q+450) :=
    (hs.union (Sparse.cube c s)).restrict (union_subset (union_subset subset_union_left
      (away_inside.trans subset_union_right)) (near_inside.trans subset_union_right))
  obtain ⟨F,hF,h₁⟩ := (sp.ready h hj).assign near_disjoint hi (h.first.trans h.inside) hv hb
  refine ⟨F,hF,((h.reduction hu sp.levels hc).add h₁).mono
    ((continuous_gain.sub continuous_const).sub (continuous_finsetSum _ fun i _ =>
      (F i).continuous)) fun x => ?_⟩
  exact le_of_eq (sub_add_sub_cancel _ _ _).symm

theorem large_rare (hs : Sparse J Q) (hc : FiniteCover C 3) (hd : Price D)
    (hb : Coefficient (Q+450) B) (hB : 0 ≤ B) (sp : Spacing R n w)
    (ha : 4+(1+2*Grid.count)+1 ≤ A) (hk : 0 < K) (hl : C*8^3 ≤ K)
    (hu : capacity Q * (D*B) ≤ K) :
    Rare (sample m).toMeasure (fun x => gain m J P T x / threshold A K) n := by
  obtain ⟨u,he⟩ := sp.select h hs
  choose F hF h₁ using fun i => h.row hs hc hb sp (he i).1
  have hv : Cell.Separated F := by
    intro i j hij a b
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨x,hx,hx'⟩ := hF i a z hz
    obtain ⟨y,hy,hy'⟩ := hF j b z hz'
    exact hij (u.injective (level_apart sp.width (near_inside hx) (near_inside hy) hx' hy'))
  have hh := Cell.total (A := capacity Q) (n := n) hd hB F hv (Fintype.card_fin _) (fun i => by
    rw [Fintype.card_coe]
    exact (he i).2)
  let E := fun i x => gain m J P T x - C*8^3*(n:ℝ)^3 - Cell.amount F i x
  have ht : Layers (sample m).toMeasure (gain m J P T) A K n (Cell.amount F) E := by
    refine ⟨Fintype.card_fin _,fun i => (h₁ i).raise ha,Cell.continuous_amount F,
      Cell.amount_nonneg F,hh.trans ?_,?_⟩
    · have hq := (capacity_pos hs.thin.nonneg).le
      have hd' := hd.pos.le
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hu (by positivity)) _
    intro i x
    dsimp only [E]
    linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (n:ℝ)^3)]
  have ha' : 1 ≤ A := by linarith only [ha,Nat.cast_nonneg (α := ℝ) Grid.count]
  exact ht.rare ha' hk sp.levels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall.Band
end
