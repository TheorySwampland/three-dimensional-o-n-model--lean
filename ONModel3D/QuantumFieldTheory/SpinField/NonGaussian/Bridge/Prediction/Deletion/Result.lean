module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Interior

/-! Interior comparison for a finite residual graph. Pass first to a common large free volume, then delete every exterior radius before comparing with the given residual table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open Filter MeasureTheory
open Threshold
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped ENNReal Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {o x y : Site} {r R : ℕ} {Λ : Finset Site} {a b : ↥Λ}
local notation "g" => freeGraph betaChi_pos.le Λ

def region (o : Site) (R : ℕ) := (box R).image (o+·)

theorem mem_region : x ∈ region o R ↔ x-o ∈ box R := by
  rw [region,Finset.mem_image]
  refine ⟨?_,fun h => ⟨x-o,h,add_sub_cancel _ _⟩⟩
  rintro ⟨z,hz,rfl⟩
  simpa using hz

theorem region_mono (o : Site) (hr : r ≤ R) : region o r ⊆ region o R := by
  intro x hx
  rw [mem_region,box_mem_iff] at hx ⊢
  exact fun i => by have := hx i; omega

theorem kept_le (a b : ↥Λ) (o : Site) (R : ℕ) :
    (∑' w, kept o R a b w) ≤ ENNReal.ofReal (response g (restrictRadii Λ (region o R)) a b) := by
  rw [← ordinary_total _ (restrict_nonneg _ _)]
  refine tsum_le_tsum fun w => ?_
  rw [kept]
  split
  · rename_i hw
    exact ordinary_mono g (restrict_nonneg _ _) (restrict_le _ _)
      (fun i hi => ite_eq_left (mem_region.mpr (hw i hi)))
  exact zero_le

variable {L : ℕ} {q : ↥Λ → ℝ}

theorem Shrink.local (hL : Shrink ν L) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (a b : ↥(region o (L*r))) (ha : a.val-o ∈ box r) (hb : b.val-o ∈ box r) :
    twoPoint ν (b.val-a.val)/2 ≤ response (freeGraph betaChi_pos.le (region o (L*r))) 1 a b := by
  obtain ⟨V,hV,h⟩ := ((eventually_ge_atTop (region o (L*r))).and
    (hL.half hν hr ha hb)).exists
  let i : ↥V := ⟨a.val,hV a.property⟩
  let j : ↥V := ⟨b.val,hV b.property⟩
  have hu := (h i j rfl rfl).trans (kept_le i j o (L*r))
  rw [restricted_response _ hV i j a.property b.property] at hu
  exact (ENNReal.ofReal_le_ofReal_iff (response_nonneg _ _ _ _)).mp hu

theorem Shrink.residual (hL : Shrink ν L) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hΛ : region o (L*r) ⊆ Λ) (hq : 0 ≤ q)
    (hclean : ∀ i : ↥Λ, i.val-o ∈ box (L*r) → q i = 1)
    (ha : a.val-o ∈ box r) (hb : b.val-o ∈ box r) :
    twoPoint ν (b.val-a.val)/2 ≤ response g q a b := by
  have hq' : restrictRadii Λ (region o (L*r)) ≤ q := by
    intro i
    rw [restrictRadii]
    split
    · rename_i hi
      exact (hclean _ (mem_region.mp hi)).ge
    exact hq i
  have sub := region_mono o (Nat.le_mul_of_pos_left r (show 0 < L by have := hL.1; omega))
  have ia : a.val ∈ region o (L*r) := sub (mem_region.mpr ha)
  have ib : b.val ∈ region o (L*r) := sub (mem_region.mpr hb)
  have hm := response_mono g hq' a b
  rw [restricted_response _ hΛ a b ia ib] at hm
  exact (hL.local hν hr ⟨a.val,ia⟩ ⟨b.val,ib⟩ ha hb).trans hm

theorem Shrink.pristine (hL : Shrink ν L) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hΛ : region o (L*r) ⊆ Λ) (hq : 0 ≤ q)
    (hclean : ∀ i : ↥Λ, i.val-o ∈ box (L*r) → q i = 1)
    {D : Finset ↥Λ} (hd : ∀ i ∈ D, i.val-o ∈ box r) :
    Relative.Pristine ν q D := by
  have sub := region_mono o (Nat.le_mul_of_pos_left r (show 0 < L by have := hL.1; omega))
  refine ⟨fun i hi => hclean i (mem_region.mp (sub (mem_region.mpr (hd i hi)))),?_⟩
  intro i hi j hj
  rw [response_comm]
  exact hL.residual hν hr hΛ hq hclean (hd j hj) (hd i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
