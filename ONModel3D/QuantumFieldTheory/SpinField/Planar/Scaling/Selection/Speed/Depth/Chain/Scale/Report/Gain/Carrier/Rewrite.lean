module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Contrast
import Mathlib.Tactic.Linarith

/-! Rewriting interior letters leaves an exact exterior term in a finite table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Reference Meet.Reading
open scoped Classical

variable {A : Type} {V W : Finset Site}

private theorem rewrite_steps (G : (↥V → A) → ℝ)
    (hG : ∀ i : ↥V, i.val ∉ W → ∀ x c, G (Function.update x i c) = G x) :
    ∀ D : Finset ↥V, (∀ i ∈ D, i.val ∉ W) →
      ∀ x y : ↥V → A, (∀ i ∉ D, x i = y i) → G x = G y := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _ x y hxy
    exact congrArg G (funext fun i => hxy i (notMem_empty _))
  | @insert i D hi ih =>
    intro hD x y hxy
    let z := Function.update x i (y i)
    have hz : G z = G x := hG i (hD i (mem_insert_self _ _)) x (y i)
    refine hz.symm.trans (ih (fun j hj => hD j (mem_insert_of_mem hj)) z y ?_)
    intro j hj
    by_cases hji : j = i
    · subst j
      exact Function.update_self i (y i) x
    · exact (Function.update_of_ne hji (y i) x).trans (hxy j (by simp [hji, hj]))

theorem rewrite_factor (h : W ⊆ V) (G : (↥V → A) → ℝ)
    (hG : ∀ i : ↥V, i.val ∉ W → ∀ x c, G (Function.update x i c) = G x) :
    ∃ g : (↥W → A) → ℝ, ∀ x, G x = g (project h x) := by
  have hfact : G.FactorsThrough (project h) := by
    intro x y hxy
    let D := univ.filter (fun i : ↥V => i.val ∉ W)
    refine rewrite_steps G hG D (fun _ hi => (mem_filter.mp hi).2) x y ?_
    intro i hi
    have hiW : i.val ∈ W := by
      by_contra hb
      exact hi (mem_filter.mpr ⟨mem_univ _, hb⟩)
    exact congrFun hxy ⟨i.val, hiW⟩
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff G).mp hfact
  exact ⟨g, fun x => congrFun hg x⟩

variable [MeasurableSpace A] {p : Letters A} {κ : ℝ}

/-- Conditional probability of one letter with every other letter fixed. -/
def oneSite (p : Letters A) (V : Finset Site) (i : ↥V) (x : ↥V → A) (c : A) : ℝ :=
  entries p V (Function.update x i c) / entries p (V.erase i.val) (project (erase_subset _ _) x)

theorem oneSite_log_ratio (hpos : ∀ S x, 0 < entries p S x) (i : ↥V) (x : ↥V → A) (c : A) :
    Real.log (oneSite p V i x c / oneSite p V i x (x i)) =
      Real.log (entries p V (Function.update x i c)) - Real.log (entries p V x) := by
  unfold oneSite
  rw [Function.update_eq_self, div_div_div_cancel_right₀ (hpos _ _).ne',
    Real.log_div (hpos _ _).ne' (hpos _ _).ne']

theorem log_factor (h : W ⊆ V) (hpos : ∀ S x, 0 < entries p S x) (F : (↥V → A) → ℝ)
    (hgrad : ∀ i : ↥V, i.val ∉ W → ∀ x c,
      Real.log (oneSite p V i x c / oneSite p V i x (x i)) =
        F (Function.update x i c) - F x) :
    ∃ g : (↥W → A) → ℝ, ∀ x, Real.log (entries p V x) = F x + g (project h x) := by
  let G (x : ↥V → A) := Real.log (entries p V x) - F x
  have hG (i : ↥V) (hi : i.val ∉ W) (x : ↥V → A) (c : A) :
      G (Function.update x i c) = G x := by
    have hx := (oneSite_log_ratio hpos i x c).symm.trans (hgrad i hi x c)
    dsimp only [G]
    linarith only [hx]
  obtain ⟨g, hg⟩ := rewrite_factor h G hG
  refine ⟨g, fun x => ?_⟩
  have hx := hg x
  dsimp only [G] at hx
  linarith only [hx]

variable [Fintype A] [MeasurableSingletonClass A]

theorem exterior_second (h : W ⊆ V) (hκ : 0 < κ) (hp : Lower p κ)
    (F : (↥V → A) → ℝ) (g : (↥W → A) → ℝ)
    (hg : ∀ x, Real.log (entries p V x) = F x + g (project h x)) :
    Meet.Mixing.second p W g ≤ (V.card : ℝ) * |Real.log κ| + Meet.Mixing.second p V F := by
  let L (x : ↥V → A) := Real.log (entries p V x)
  let B : ℝ := (V.card : ℝ) * |Real.log κ|
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hpos := positive hp hκ
  have hL : Meet.Mixing.second p V L ≤ B := by
    apply (Real.sqrt_le_sqrt _).trans_eq (Real.sqrt_sq hB)
    unfold Meet.Mixing.mean
    calc
      _ ≤ ∑ x, entries p V x * B ^ 2 := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
        have hlog := Meet.Taylor.floor_log hκ hp V x
        have ha : |L x| ≤ B := abs_le.mpr ⟨hlog.1, hlog.2.trans hB⟩
        change L x ^ 2 ≤ B ^ 2
        rw [← sq_abs (L x)]
        exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      _ = _ := by rw [← sum_mul, total, one_mul]
  have he : g ∘ project h = L - F := by
    funext x
    change g (project h x) = L x - F x
    have hx : L x = F x + g (project h x) := hg x
    linarith only [hx]
  calc
    _ = ‖(Hilbert.tests p).expand W g‖ := Meet.Fisher.expand_second hpos g
    _ = ‖(Hilbert.tests p).expand V L - (Hilbert.tests p).expand V F‖ := by
      rw [(Hilbert.tests p).expand_refine h, he, Tests.expand_sub]
    _ ≤ ‖(Hilbert.tests p).expand V L‖ + ‖(Hilbert.tests p).expand V F‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add
      ((Meet.Fisher.expand_second hpos L).symm.trans_le hL)
      (Meet.Fisher.expand_second hpos F).symm.le

theorem rewrite_log (h : W ⊆ V) (hκ : 0 < κ) (hp : Lower p κ) (F : (↥V → A) → ℝ)
    (hgrad : ∀ i : ↥V, i.val ∉ W → ∀ x c,
      Real.log (oneSite p V i x c / oneSite p V i x (x i)) =
        F (Function.update x i c) - F x) :
    ∃ g : (↥W → A) → ℝ, (∀ x, Real.log (entries p V x) = F x + g (project h x)) ∧
      Meet.Mixing.second p W g ≤ (V.card : ℝ) * |Real.log κ| + Meet.Mixing.second p V F := by
  obtain ⟨g, hg⟩ := log_factor h (positive hp hκ) F hgrad
  exact ⟨g, hg, exterior_second h hκ hp F g hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
