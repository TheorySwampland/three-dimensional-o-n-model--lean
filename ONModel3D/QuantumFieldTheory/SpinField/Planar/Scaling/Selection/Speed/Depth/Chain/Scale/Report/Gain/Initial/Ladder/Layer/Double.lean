module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Layer.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Layer.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two white tables on one spin sample. The first has fixed precisions
on its own cells. The second has fine cells inside height cells with
independent heights and fixed bounded factors. Together they form one
layered table whose panel is a loaded height panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Equator.Window
open Recovery.Letter.Window (Near)
open Recovery.Letter.White (signal)
open Recovery.Letter.Height (panel targets mem_targets)
open Block (width)
open scoped ENNReal Topology Classical

variable {I₀ I₁ I₂ : Type} [Fintype I₀] [Fintype I₁] [Fintype I₂]

structure Double (n : ℕ) (d K m : ℝ) (c : Site) (L : ℕ) (v : Site)
    (C : Near × I₀ → Finset Site) (tag : Near × I₀ → Bool)
    (D₁ : I₁ → Finset Site) (t : I₁ → Bool) (D₂ : I₂ → Finset Site) (h : I₂ → Near × I₀)
    (a : I₁ → ℝ) (κ : I₂ → ℝ) : Prop where
  heights : Recovery.Letter.Height.Test n c L v C tag
  inner : ∀ k, tag k = false → C k ⊆ Block.centralBox c L v
  outer : ∀ k, tag k = true → C k ⊆ Block.distantBox c L v
  first : Pairwise fun i j => Disjoint (D₁ i) (D₁ j)
  second : Pairwise fun i j => Disjoint (D₂ i) (D₂ j)
  ball : ∀ i, D₁ i ⊆ Block.ball c L v 3
  tags : ∀ i, ∀ x ∈ D₁ i, ∀ k, x ∈ C k → tag k = t i
  inside : ∀ j, D₂ j ⊆ C (h j)
  cover : ∀ k, ∀ x ∈ C k, ∃ j, x ∈ D₂ j
  small₁ : ∀ i, ∀ x ∈ D₁ i, ∀ z ∈ D₁ i, ‖x-z‖ ≤ d * width L
  small₂ : ∀ j, ∀ x ∈ D₂ j, ∀ z ∈ D₂ j, ‖x-z‖ ≤ d * width L
  positive : ∀ i, 0 < a i
  bound : ∀ i, a i ≤ K*m
  factor : ∀ j, κ j ∈ Set.Icc 1 K

/-- The amplitude of every row, in the units of the tile. -/
def doubleAmp (X m : ℝ) (h : I₂ → Near × I₀) (a : I₁ → ℝ) (κ : I₂ → ℝ)
    (e : Near → I₀ → unitInterval) : I₁ ⊕ I₂ → ℝ :=
  Sum.elim (fun i => Real.sqrt (a i / X))
    fun j => Real.sqrt (κ j * (m * (1 + (e (h j).1 (h j).2 : ℝ))) / X)

def firstWeight (D₁ : I₁ → Finset Site) (a : I₁ → ℝ) (x : Site) : ℝ :=
  ∑ i, if x ∈ D₁ i then a i else 0

def secondFactor (D₂ : I₂ → Finset Site) (κ : I₂ → ℝ) (x : Site) : ℝ :=
  if hx : ∃ j, x ∈ D₂ j then κ hx.choose else 1

variable {n : ℕ} {d K m : ℝ} {c v : Site} {L : ℕ} {C : Near × I₀ → Finset Site}
    {tag : Near × I₀ → Bool} {D₁ : I₁ → Finset Site} {t : I₁ → Bool} {D₂ : I₂ → Finset Site}
    {h : I₂ → Near × I₀} {a : I₁ → ℝ} {κ : I₂ → ℝ}

omit [Fintype I₁] [Fintype I₂] in
theorem at_most_one {I : Type} [Fintype I] {D : I → Finset Site}
    (hD : Pairwise fun i j => Disjoint (D i) (D j)) (x : Site) : #{i | x ∈ D i} ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj => by_contra fun hn => ?_
  exact disjoint_left.mp (hD hn) (mem_filter.mp hi).2 (mem_filter.mp hj).2

omit [Fintype I₂] in
theorem Double.first_mem (H : Double n d K m c L v C tag D₁ t D₂ h a κ) (hK : 0 ≤ K*m) (x : Site) :
    firstWeight D₁ a x ∈ Set.Icc 0 (K*m) := by
  refine ⟨sum_nonneg fun i _ => ?_,?_⟩
  · split_ifs
    · exact (H.positive i).le
    · exact le_rfl
  · unfold firstWeight
    rw [← sum_filter]
    refine (sum_le_card_nsmul _ _ (K*m) fun i _ => H.bound i).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left hK (by exact_mod_cast at_most_one H.first x)

omit [Fintype I₁] in
theorem Double.factor_mem (H : Double n d K m c L v C tag D₁ t D₂ h a κ) (hK : 1 ≤ K) (x : Site) :
    secondFactor D₂ κ x ∈ Set.Icc 1 K := by
  unfold secondFactor
  split_ifs
  · exact H.factor _
  · exact ⟨le_rfl,hK⟩

omit [Fintype I₁] in
theorem Double.factor_eq (H : Double n d K m c L v C tag D₁ t D₂ h a κ) {x : Site} {j : I₂}
    (hx : x ∈ D₂ j) : secondFactor D₂ κ x = κ j := by
  have hex : ∃ j, x ∈ D₂ j := ⟨j,hx⟩
  unfold secondFactor
  rw [dite_eq_left hex]
  exact congrArg κ (by_contra fun hn => disjoint_left.mp (H.second hn) hex.choose_spec hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
