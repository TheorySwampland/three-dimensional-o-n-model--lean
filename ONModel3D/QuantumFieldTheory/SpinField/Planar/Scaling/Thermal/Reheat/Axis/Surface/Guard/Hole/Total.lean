module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic

/-! Group a displacement by its starts. Each pair uses its own
convergent face predictors and the row sum is bounded independently
of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian (twoPoint)
open NonGaussian.Threshold (axial)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites through misses Side face)
open Equator.Arm.Opening.Guard (missing)
open Equator.Arm.Opening.Guard.Hole (Fits shift mem_cube fits by_displacement box_grow)
open Equator.Window.Bridge (Channel)
open Detect.Window.Bridge (miss miss_at)
open scoped ENNReal

variable {Λ J U V X : Finset Site} {o x : Site} {m r R : ℕ} {δ : ℝ}
    {β : ℝ} [Detect.Coupling β] {μ : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

def Exits (β : ℝ) [Detect.Coupling β] (μ : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)) (Λ : Finset Site)
    (o : Site) (R : ℕ) (x y : Site) : Prop :=
  ∀ e : Side, ∀ a b : ↥Λ, a.val = x → b.val = y →
    through (freeGraph (Detect.coupling_pos β).le Λ) (observedSites Λ (face o R e)) a b ≤
      ENNReal.ofReal (2 * axial μ R)

theorem inner_finite (hμ : Detect.Row β μ) (a b : ↥(box m)) :
    inner β J o R x a b ≠ ⊤ := by
  classical
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
    (r := twoPoint μ (b.val - a.val))) ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (hμ.response_le_twoPoint le_rfl a b))
  rw [← NonGaussian.Bridge.ordinary_total _ zero_le_one]
  refine tsum_le_tsum fun w => ?_
  dsimp only
  split
  · exact le_rfl
  exact zero_le

theorem miss_le (hμ : Detect.Row β μ) (h : Fits Λ o R m x)
    (h0 : (0:Site) ∈ box m) (b : ↥(box m)) (he : Exits β μ Λ o R x (x + b.val)) :
    miss β μ J x (x + b.val) Λ ≤
      ((inner β J o R x ⟨0,h0⟩ b).toReal + 12 * axial μ R) / twoPoint μ b.val := by
  have hz : (shift h.room ⟨0,h0⟩).val = x := add_zero x
  have hb : (shift h.room b).val = x + b.val := rfl
  have hm := miss_at (β := β) μ J (shift h.room ⟨0,h0⟩) (shift h.room b)
  rw [hz,hb,add_sub_cancel_left] at hm
  rw [hm,Channel.fraction]
  refine div_le_div_of_nonneg_right ?_ (hμ.active.twoPoint_pos _).le
  have hx := hμ.axial_nonneg R
  have hl := misses_le β (J := J) (o := o) (R := R) h.room h.cover ⟨0,h0⟩ b
    (by simpa only [add_zero] using h.start)
  have hs : (∑ e : Side, through (freeGraph (Detect.coupling_pos β).le Λ)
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
theorem row (hμ : Detect.Row β μ) (h : ∀ x ∈ X, Fits Λ o R m x)
    (h0 : (0:Site) ∈ box m) (b : ↥(box m))
    (he : ∀ x ∈ X, Exits β μ Λ o R x (x + b.val))
    (hX : ∀ x ∈ X, 1 ≤ x 0 ∧ x 0 ≤ r) (hb : ∀ x ∈ X, x 0 + b.val 0 ≤ 0)
    (hδ : 12 * axial μ R ≤ δ * twoPoint μ b.val) :
    (∑ x ∈ X, miss β μ J x (x + b.val) Λ) ≤
      (r * (missing J o R).card : ℕ) + X.card * δ := by
  have hg := hμ.active.twoPoint_pos b.val
  have hs : (∑ x ∈ X, (inner β J o R x ⟨0,h0⟩ b).toReal) ≤
      (r * (missing J o R).card : ℕ) * twoPoint μ b.val := by
    rw [← ENNReal.toReal_sum fun x _ => inner_finite hμ _ _]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (inner_sum hμ hX b h0 hb)
  refine (sum_le_sum fun x hx => miss_le hμ (h x hx) h0 b (he x hx)).trans ?_
  rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,div_le_iff₀ hg,add_mul]
  refine add_le_add hs ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)

theorem exits (hμ : Detect.Row β μ) (hr : 2*r ≤ R)
    (hU : U ⊆ move o (box r)) (hV : V ⊆ move o (box r)) :
    ∀ᶠ Λ : Finset Site in atTop, ∀ x ∈ U, ∀ y ∈ V, Exits β μ Λ o R x y :=
  (eventually_all_finset U).mpr fun _ hx => (eventually_all_finset V).mpr fun _ hy =>
    eventually_all.mpr fun e => by
      rw [hμ.state]
      exact Length.Interior.hits ⟨hμ.pos,hμ.le⟩ (mem_cube.mp (hU hx)) (mem_cube.mp (hV hy)) hr e

/-- Few missing sites in a large cube leave little mass between the panels. -/
theorem total (hμ : Detect.Row β μ) (hr : 2*r ≤ R)
    (hU : U ⊆ move o (box r)) (hV : V ⊆ move o (box r))
    (hu : ∀ x ∈ U, 1 ≤ x 0 ∧ x 0 ≤ r) (hv : ∀ y ∈ V, y 0 ≤ 0)
    (hδ : ∀ d ∈ box (2*r), 12 * axial μ R ≤ δ * twoPoint μ d) :
    ∀ᶠ Λ : Finset Site in atTop, (∑ x ∈ U, ∑ y ∈ V, miss β μ J x y Λ) ≤
      (box (2*r)).card * (r * (missing J o R).card : ℕ) + (U.card * V.card : ℝ) * δ := by
  filter_upwards [exits hμ hr hU hV,eventually_ge_atTop (move o (box (r+(r+R))))] with Λ he hΛ
  have hc : (U.card * V.card : ℝ) * δ =
      ∑ d ∈ box (2*r), ((U.filter fun x => x + d ∈ V).card : ℝ) * δ := by
    rw [← sum_mul]
    congr 1
    have h := by_displacement hU hV (fun _ _ => 1)
    simpa only [sum_const,nsmul_eq_mul,mul_one] using h
  rw [by_displacement hU hV,hc,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have h0 : (0:Site) ∈ box (r+R) := by
    rw [box_mem_iff]
    intro i
    rw [Pi.zero_apply]
    omega
  exact row hμ (m := r+R) (fun x hx => fits hr (hU (mem_filter.mp hx).1) hΛ) h0
    ⟨d,box_grow (by omega) hd⟩
    (fun x hx => he x (mem_filter.mp hx).1 _ (mem_filter.mp hx).2)
    (fun x hx => hu x (mem_filter.mp hx).1) (fun x hx => hv _ (mem_filter.mp hx).2) (hδ d hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole
end
