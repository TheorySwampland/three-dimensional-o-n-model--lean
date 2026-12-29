module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Island.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Island.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Bounded information after a planar record

The block bound passes to the infinite free state. A planar set of
bounded size at the given scale is read in a bounded number of blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Prior.Sheet (Covered)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi Layer.marginalEntropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J P Q : Finset Site}

theorem flat_covered (h : Flat J) : Covered 2 1 J :=
  sheets (n := 0) (X := ∅) (ρ := 0) fun x hx => Or.inl (h x hx)

theorem cmi_fresh (ν : ProbabilityMeasure (SpinConfiguration 2)) (J P Q : Finset Site) :
    Layer.cmi ν J (P \ J) (Q \ J) = Layer.cmi ν J P Q := by
  have h (A : Finset Site) : J ∪ (A \ J) = J ∪ A := Finset.union_sdiff_self_eq_union
  have h' : (J ∪ P) ∪ (Q \ J) = (J ∪ P) ∪ Q := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  simp only [Layer.cmi,h,h']

theorem block_infinite (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℕ, 1 ≤ s → ∀ (o : Site) (J P Q : Finset Site), Covered k b J →
      P ⊆ move o (box s) → Disjoint Q (move o (box (2*s))) → Layer.cmi ν J P Q ≤ C := by
  obtain ⟨C,hC,h⟩ := Prior.Sheet.bound k b
  refine ⟨C,hC,fun s hs o J P Q hj hp hq => ?_⟩
  rw [← cmi_fresh]
  refine le_of_tendsto (cmi_limit hν J _ _) ?_
  filter_upwards [eventually_subset_box (move o (box (8*s))),eventually_subset_box J,
    eventually_subset_box Q] with n h₁ h₂ h₃
  exact h n s o hs h₁ J _ _ h₂ hj (Finset.sdiff_subset.trans hp) (Finset.sdiff_subset.trans h₃)
    (hq.mono_left Finset.sdiff_subset) Finset.sdiff_disjoint Finset.sdiff_disjoint

theorem planar_bound (hν : IsFreeBoundaryState betaChi ν) {K s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∀ J P Q : Finset Site, Flat J → Flat P →
      (∀ x ∈ P, ‖x‖ ≤ K*r) → (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) → Layer.cmi ν J P Q ≤ C := by
  obtain ⟨C,hC,h⟩ := block_infinite hν 2 1
  let N := ⌈K/(s/4)⌉₊
  refine ⟨(cells N).card*C,by positivity,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop hs).eventually_gt_atTop 4,eventually_gt_atTop (0:ℝ)]
    with r hr h₀
  intro J P Q hj hp hk hd
  have hr' : 4 < s*r := hr
  have hl : 0 < s/4*r := by positivity
  rw [← cmi_fresh,Recovery.Layer.cmi_eq]
  refine Prior.Square.blocks (Layer.marginalEntropy ν) J (P \ J) (Q \ J) (cells N)
    (cell (s/4*r)) hC Finset.sdiff_disjoint (fun x hx => cell_mem hl ?_) fun q hq I _ hi _ hn => ?_
  · refine (hk x (Finset.mem_sdiff.mp hx).1).trans ?_
    have h₁ : K ≤ N*(s/4) := (div_le_iff₀ (show 0 < s/4 by positivity)).mp (Nat.le_ceil (K/(s/4)))
    have h₂ := mul_le_mul_of_nonneg_right h₁ h₀.le
    linarith only [h₂]
  obtain ⟨o,ho⟩ := hn
  have h₃ := Nat.ceil_lt_add_one hl.le
  rw [← Recovery.Layer.cmi_eq]
  have mem {x : Site} (hx : x ∈ (P \ J).filter (cell (s/4*r) · = q)) : x ∈ P :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  refine h ⌈s/4*r⌉₊ (Nat.one_le_ceil_iff.mpr hl) o I _ _ (flat_covered fun x hx => ?_)
    (fun x hx => mem_cube.mpr ?_) (Finset.disjoint_left.mpr fun y hy hz => ?_)
  · exact (Finset.mem_union.mp (hi hx)).elim (hj x) fun hx => hp x (Finset.mem_sdiff.mp hx).1
  · exact (cell_near hl ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp ho).2.symm)).trans
      (Nat.le_ceil _)
  have h₅ := mem_cube.mp hz
  have h₆ := hd o (mem ho) y (Finset.mem_sdiff.mp hy).1
  rw [norm_sub_rev] at h₅
  push_cast at h₅
  linarith only [h₅,h₆,h₃,hr']

theorem ball_bound (hν : IsFreeBoundaryState betaChi ν) {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∀ J P Q : Finset Site, Flat J →
      (∀ x ∈ P, ‖x‖ ≤ K*r) → (∀ y ∈ Q, 3*K*r ≤ ‖y‖) → Layer.cmi ν J P Q ≤ C := by
  obtain ⟨C,hC,h⟩ := block_infinite hν 2 1
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop hK).eventually_gt_atTop 2,eventually_gt_atTop (0:ℝ)]
    with r hr h₀
  intro J P Q hj hp hq
  have hr' : 2 < K*r := hr
  have hl : 0 < K*r := by positivity
  have h₃ := Nat.ceil_lt_add_one hl.le
  refine h ⌈K*r⌉₊ (Nat.one_le_ceil_iff.mpr hl) 0 J P Q (flat_covered hj)
    (fun x hx => mem_cube.mpr ?_) (Finset.disjoint_left.mpr fun y hy hz => ?_)
  · rw [sub_zero]
    exact (hp x hx).trans (Nat.le_ceil _)
  have h₅ := mem_cube.mp hz
  rw [sub_zero] at h₅
  push_cast at h₅
  linarith only [h₅,hq y hy,h₃,hr']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
