module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Change.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite interaction graph gives a submodular table of spins
and Gaussian readings. To see that extra readings of revealed spins
are free, use their conditional likelihood from a free box. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Table

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Equator.Window.Ramp
open Equator.Window.Bridge (Layout)
open White (Tag same base labels charge)
open Equator.Window.Ramp.Dual (values cost)
open Budget.Centered (labels_subset)

variable {E : Type} [Fintype E] {Λ J : Finset Site} {D : Finset Tag}
    (g : NonGaussian.Bridge.Graph ↥Λ E) (σ : SpinConfiguration 2) (X : ℝ)

local notation "μ" => graphLaw g σ

private theorem bounded (hj : J ⊆ Λ) (hd : ∀ j ∈ D, j.1 ∈ Λ) :
    BddAbove (values same base (White.law μ X) (labels J D)) := by
  have h := graph_density (Layout.of_table D X hd) g σ hj
  refine ⟨∫ p, entry (S := J) (Layout.of_table D X hd) g p ∂White.law μ X,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact h.bound u hu

theorem submodular : Submodular (Shell.H μ X Λ) := by
  have hb : Dual.Bounded (Shell.agrees Λ) base (White.law μ X) := by
    intro A
    have h := bounded g σ X (Shell.inside Λ A).1 (Shell.inside Λ A).2
    rw [Shell.labels_eq] at h
    simp only [values,Shell.restrict_uses] at h ⊢
    exact h
  intro A B
  have hs := (Shell.independent Λ).submodular hb A B
  have he := sum_union_inter (s₁ := A) (s₂ := B)
    (f := fun i => if Shell.site i ∈ Λ then charge μ X i else 0)
  simp only [Shell.H_eq]
  linarith only [hs,he]

private theorem insert_formula (hJ : J ⊆ Λ) (hD : ∀ j ∈ D, j.1 ∈ Λ)
    {j : Tag} (hj : j ∉ D) (hi : j.1 ∈ J) :
    White.H μ X (insert (Sum.inr j) (labels J D)) = White.H μ X (labels J D) := by
  let ν := volumeLaw betaChi (neighborhood Λ) 0 PhaseDiagram.XY.aligned
  have hν : ResamplesWindow betaChi Λ ν := fun G =>
    integral_resample_of_interior betaChi (Subset.refl _) 0 _ (observe G)
  have hn : Sum.inr j ∉ labels J D := by simp [labels,truth,hj]
  have he : insert (Sum.inr j) (labels J D) = labels J (insert j D) := by
    simp [labels,union_insert]
  have hu : ∀ k ∈ insert j D, k.1 ∈ Λ := by
    intro k hk
    rcases mem_insert.mp hk with rfl|h
    · exact hJ hi
    · exact hD _ h
  have hi' := Change.log_integrable μ ν X Λ J D
  have hl := Change.conditional (White.law_density X hν hJ hu) (White.law_density X hν hJ hD)
    (Change.log_integrable μ ν X Λ J _) hi' (labels_subset (Subset.refl _) (subset_insert _ _))
    (bounded g σ X hJ hu)
  simp only [Shell.density_insert ν X Λ hj hi,Real.log_mul (White.density_pos _ _ _ _ _ _).ne'
    (Real.exp_ne_zero _), Real.log_exp] at hl
  unfold Budget.Centered.logDensity at hi'
  rw [integral_add hi' (White.score_integrable μ X j),add_sub_cancel_left,← he] at hl
  have hc : cost same base (White.law μ X) (insert (Sum.inr j) (labels J D)) =
      cost same base (White.law μ X) (labels J D) + ∫ p, White.entry X j p ∂White.law μ X := by
    refine le_antisymm (Dual.cost_le fun u hu => ?_) hl
    exact (White.upper_increment μ X u hu hn).trans (add_le_add
      (le_csSup (bounded g σ X hJ hD) ⟨_,(White.noiseReset j).uses (u := u) hu,rfl⟩) le_rfl)
  rw [White.H,White.H,hc,sum_insert hn,charge]
  ring

private theorem known (A : Finset Label) (i : Site) (v : ℝ) (hi : Sum.inl i ∈ A) :
    Shell.H μ X Λ (insert (Sum.inr (i,v)) A) = Shell.H μ X Λ A := by
  unfold Shell.H Shell.restrict
  rw [filter_insert]
  split
  · rename_i h
    by_cases hk : Sum.inr (i,v) ∈ Shell.restrict Λ A
    · exact congrArg (White.H μ X) (insert_eq_of_mem hk)
    have he := insert_formula g σ X (Shell.inside Λ A).1 (Shell.inside Λ A).2
      (j := (i,v)) (by simpa only [mem_toRight] using hk)
      (mem_toLeft.mpr (mem_filter.mpr ⟨hi,h⟩))
    rw [Shell.labels_eq] at he
    exact he
  rfl

private theorem generate {B D : Finset Label} (h : ∀ i ∈ sites D, Sum.inl i ∈ B) :
    Shell.H μ X Λ (B ∪ D) = Shell.H μ X Λ B := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    have hk : Sum.inl (Sum.elim id Prod.fst x) ∈ B :=
      h _ (mem_image_of_mem _ (mem_insert_self _ _))
    have he := ih (fun i hi => h _ (image_mono (Sum.elim id Prod.fst) (subset_insert x D) hi))
    rw [union_insert]
    cases x with
    | inl i =>
      exact (congrArg (Shell.H μ X Λ)
        (insert_eq_of_mem (mem_union_left D (show Sum.inl i ∈ B from hk)))).trans he
    | inr iv => exact (known g σ X (B ∪ D) iv.1 iv.2 (mem_union_left D hk)).trans he

theorem private_channels (A : Finset Label) {B D : Finset Label}
    (h : ∀ i ∈ sites D, Sum.inl i ∈ B) : cmi (Shell.H μ X Λ) A B D = 0 := by
  rw [cmi,generate g σ X h,generate g σ X (fun i hi => mem_union_right A (h i hi))]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Table
end
