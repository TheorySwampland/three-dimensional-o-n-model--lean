module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole.Count
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-! # The mass of walks through a sparse layer, summed over both panels

Pairs are grouped by their displacement. The number of missing sites
bounds the walks inside a large cube. All other walks leave that cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos axial axial_nonneg twoPoint_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites through misses Side face eventually_face)
open Window.Bridge (miss miss_at Channel.fraction)
open Stress.Fixed.Construction.Displacement
open scoped ENNReal

variable {Λ J U V X : Finset Site} {o x : Site} {m r R : ℕ} {δ : ℝ}
    {μ : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

theorem mem_cube : x ∈ move o (box r) ↔ x - o ∈ box r := by
  simpa only [add_sub_cancel] using mem_move (Λ := box r) o (x - o)

/-- Both large cubes contain all relative words. -/
structure Fits (Λ : Finset Site) (o : Site) (R m : ℕ) (x : Site) : Prop where
  room : ∀ z ∈ box m, x + z ∈ Λ
  cover : ∀ z, z - o ∈ box R → z - x ∈ box m
  start : x - o ∈ box R

def Exits (μ : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)) (Λ : Finset Site)
    (o : Site) (R : ℕ) (x y : Site) : Prop :=
  ∀ e : Side, ∀ a b : ↥Λ, a.val = x → b.val = y →
    through (freeGraph betaChi_pos.le Λ) (observedSites Λ (face o R e)) a b ≤
      ENNReal.ofReal (2 * axial μ R)

theorem inner_finite (hμ : IsFreeBoundaryState betaChi μ) (a b : ↥(box m)) :
    inner J o R x a b ≠ ⊤ := by
  classical
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
    (r := twoPoint μ (b.val - a.val))) ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (NonGaussian.Bridge.response_le_twoPoint hμ le_rfl a b))
  rw [← NonGaussian.Bridge.ordinary_total _ zero_le_one]
  refine tsum_le_tsum fun w => ?_
  dsimp only
  split
  · exact le_rfl
  exact zero_le

theorem miss_le (hμ : IsFreeBoundaryState betaChi μ) (h : Fits Λ o R m x)
    (h0 : (0:Site) ∈ box m) (b : ↥(box m)) (he : Exits μ Λ o R x (x + b.val)) :
    miss μ J x (x + b.val) Λ ≤
      ((inner J o R x ⟨0,h0⟩ b).toReal + 12 * axial μ R) / twoPoint μ b.val := by
  have hz : (shift h.room ⟨0,h0⟩).val = x := add_zero x
  have hb : (shift h.room b).val = x + b.val := rfl
  have hm := miss_at μ J (shift h.room ⟨0,h0⟩) (shift h.room b)
  rw [hz,hb,add_sub_cancel_left] at hm
  rw [hm,Channel.fraction]
  refine div_le_div_of_nonneg_right ?_ (twoPoint_pos hμ _).le
  have hx := axial_nonneg hμ R
  have hl := misses_le (J := J) (o := o) (R := R) h.room h.cover ⟨0,h0⟩ b
    (by simpa only [add_zero] using h.start)
  have hs : (∑ e : Side, through (freeGraph betaChi_pos.le Λ)
      (observedSites Λ (face o R e)) (shift h.room ⟨0,h0⟩) (shift h.room b)) ≤
      ENNReal.ofReal (12 * axial μ R) := by
    refine (sum_le_sum fun e _ => he e _ _ hz hb).trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),sum_const,card_univ,
      show Fintype.card Side = 6 by decide,nsmul_eq_mul]
    congr 1
    norm_num
    ring
  have hi := inner_finite (J := J) (o := o) (R := R) (x := x) hμ ⟨0,h0⟩ b
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hi,ENNReal.ofReal_ne_top⟩)
    (hl.trans (add_le_add le_rfl hs))).trans_eq ?_
  rw [ENNReal.toReal_add hi ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)]

/-- One displacement: a full row of starts shares the missing sites. -/
theorem row (hμ : IsFreeBoundaryState betaChi μ) (h : ∀ x ∈ X, Fits Λ o R m x)
    (h0 : (0:Site) ∈ box m) (b : ↥(box m))
    (he : ∀ x ∈ X, Exits μ Λ o R x (x + b.val))
    (hX : ∀ x ∈ X, 1 ≤ x 0 ∧ x 0 ≤ r) (hb : ∀ x ∈ X, x 0 + b.val 0 ≤ 0)
    (hδ : 12 * axial μ R ≤ δ * twoPoint μ b.val) :
    (∑ x ∈ X, miss μ J x (x + b.val) Λ) ≤
      (r * (missing J o R).card : ℕ) + X.card * δ := by
  have hg := twoPoint_pos hμ b.val
  have hs : (∑ x ∈ X, (inner J o R x ⟨0,h0⟩ b).toReal) ≤
      (r * (missing J o R).card : ℕ) * twoPoint μ b.val := by
    rw [← ENNReal.toReal_sum fun x _ => inner_finite hμ _ _]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (inner_sum hμ hX b h0 hb)
  refine (sum_le_sum fun x hx => miss_le hμ (h x hx) h0 b (he x hx)).trans ?_
  rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,div_le_iff₀ hg,add_mul]
  refine add_le_add hs ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)

theorem by_displacement (hU : U ⊆ move o (box r)) (hV : V ⊆ move o (box r))
    (F : Site → Site → ℝ) :
    (∑ x ∈ U, ∑ y ∈ V, F x y) =
      ∑ d ∈ box (2*r), ∑ x ∈ U.filter (fun x => x + d ∈ V), F x (x + d) := by
  rw [← sum_product',← sum_fiberwise_of_maps_to (s := U ×ˢ V) (t := box (2*r))
    (g := fun p => p.2 - p.1)]
  · refine sum_congr rfl fun d _ => ?_
    refine sum_nbij' (fun p => p.1) (fun x => (x,x + d)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp hp
      refine mem_filter.mpr ⟨h₁,?_⟩
      rw [← he,add_sub_cancel]
      exact h₂
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,add_sub_cancel_left _ _⟩
    · intro p hp
      have he := (mem_filter.mp hp).2
      exact Prod.ext rfl (by rw [← he]; exact add_sub_cancel _ _)
    · intro x _
      rfl
    intro p hp
    have he := (mem_filter.mp hp).2
    rw [← he,add_sub_cancel]
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  have ha := (box_mem_iff _ _).mp (mem_cube.mp (hU h₁))
  have hb := (box_mem_iff _ _).mp (mem_cube.mp (hV h₂))
  refine (box_mem_iff _ _).mpr fun i => ?_
  have h₃ := ha i
  have h₄ := hb i
  simp only [Pi.sub_apply] at h₃ h₄ ⊢
  push_cast
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole
end
