module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Move
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two endpoint payments have equal rotational averages -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}
variable {s : ℝ}

def top (r a e : ℝ) := prior r a e ∩ {z | 0 < z.im}
def bottom (r a e : ℝ) := prior r a e ∩ {z | z.im < 0}

theorem window_top (r a e : ℝ) : Sweep.Window (top r a e) :=
  ⟨(window_prior ..).measurable.inter
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet,
    (window_prior ..).bounded.subset inter_subset_left⟩

theorem window_bottom (r a e : ℝ) : Sweep.Window (bottom r a e) :=
  ⟨(window_prior ..).measurable.inter
    (isOpen_lt Complex.continuous_im continuous_const).measurableSet,
    (window_prior ..).bounded.subset inter_subset_left⟩

theorem prior_pair (hr : 0 < r) (ha : a ≤ 1/8) (e : ℝ) :
    prior r a e = top r a e ∪ bottom r a e := by
  refine Subset.antisymm ?_ (union_subset inter_subset_left inter_subset_left)
  intro z hz
  have hi : r-a*r < |z.im| := hz.2.2
  have hh : 0 < |z.im| := by
    linarith only [hi,mul_le_mul_of_nonneg_right ha hr.le,hr]
  exact (ne_iff_lt_or_gt.mp (abs_pos.mp hh)).elim
    (fun h => Or.inr ⟨hz,h⟩) fun h => Or.inl ⟨hz,h⟩

theorem shoulder (r a e : ℝ) : seam r e ∪ rest r a e = D r \ prior r a e := by
  have h₁ : prior r a e ⊆ keep r e := inter_subset_left
  have h₂ : keep r e ⊆ D r := union_subset inter_subset_left inter_subset_left
  unfold rest seam
  grind

theorem cost_pair (S : Finset Sweep.Site → ℝ) (r l a e : ℝ) :
    price S (bottom r a e) (D r \ prior r a e) (cap r l) =
      price S (top r a e) (D r \ prior r a e) (cap r l) := by
  have hp (z : ℂ) : -z ∈ prior r a e ↔ z ∈ prior r a e := by
    simp only [prior,ends,keep,K,L,mem_inter_iff,mem_union,mem_ofPred_eq,
      disk,norm_neg,Complex.neg_im,abs_neg,Complex.neg_re]
    grind
  have hm (z : ℂ) : -z ∈ top r a e ↔ z ∈ bottom r a e := by
    simp only [top,bottom,mem_inter_iff,mem_ofPred_eq,Complex.neg_im,hp,neg_pos]
  have hh (z : ℂ) : -z ∈ D r \ prior r a e ↔ z ∈ D r \ prior r a e := by
    simp only [Set.mem_sdiff,disk,norm_neg,hp]
  have hg (z : ℂ) : -z ∈ cap r l ↔ z ∈ cap r l := by
    simp only [cap,Set.mem_sdiff,mem_strip,disk,norm_neg,Complex.neg_im,abs_neg,Complex.neg_re]
    grind
  have hc (W : Set ℂ) (hw : Sweep.Window W) (h : ∀ z, -z ∈ W ↔ z ∈ W) :
      average S (bottom r a e ∪ W) = average S (top r a e ∪ W) := by
    refine average_rotate S ((window_top ..).union hw) ((window_bottom ..).union hw) (-1) ?_
    exact fun z => by simp only [rotation_apply,Circle.coe_neg,Circle.coe_one,neg_one_mul,
      mem_union,h,hm]
  rw [price,price,hc _ ((window_D r).sdiff (window_prior ..)) hh,hc _ (window_cap ..) hg]

theorem prior_bound (hs : Submodular S) (hr : 0 < r) (ha : a ≤ 1/8) (l e : ℝ) :
    price S (prior r a e) (seam r e ∪ rest r a e) (cap r l) ≤
      2 * price S (top r a e) (D r \ prior r a e) (cap r l) := by
  rw [shoulder]
  have hp : prior r a e ⊆ D r := inter_subset_right.trans inter_subset_left
  have h₁ : Disjoint (top r a e) (bottom r a e) :=
    disjoint_left.mpr fun z hz hw => (show 0 < z.im from hz.2).not_gt hw.2
  have ht := Step.union_le hs (window_top r a e) (window_bottom r a e)
    ((window_D r).sdiff (window_prior ..)) (window_cap r l) h₁
    (by rw [← prior_pair hr ha]; exact disjoint_sdiff_self_right)
    (by rw [← prior_pair hr ha]; exact disjoint_sdiff_self_right.mono_left hp)
  rw [← prior_pair hr ha,cost_pair,← two_mul] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
