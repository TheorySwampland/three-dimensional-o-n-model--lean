module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Cubic

/-! Use the same path for both marked windows, keeping the vacuum
subtraction inside the second moment. Only the finite-volume limit
at a fixed ordinary endpoint is taken here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open Filter MeasureTheory Threshold Bridge
open ResidencePower (Cubic first second square_le tendsto_first tendsto_second)
open StatisticalMechanics.PhaseDiagram.XY (freeLaw)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {E F S : Finset Site}
  {b : Site} {M : ℝ}

def secondSum (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : Site)
    (E F : Finset Site) := ∑ x ∈ E, ∑ y ∈ F, second ν b x y / 2

theorem lower_square (hE : E ⊆ S) (hF : F ⊆ S) (hM : 0 < M)
    (h : Cubic ν b E F S M) :
    (max 0 (secondSum ν b E F))^2 ≤ M * ∑ x ∈ S, first ν b x := by
  obtain ⟨Ω,W,w,hw,hm⟩ := h
  let Z := ∑ x ∈ S, w x
  have hz : 0 ≤ Z := Finset.sum_nonneg hw.nonneg
  have ht : secondSum ν b E F ≤ W (Z^2) := by
    have hp := Finset.sum_le_sum (s := E) fun x hx => Finset.sum_le_sum (s := F)
      fun y hy => hw.two x hx y hy
    simp only [← map_sum,← Finset.mul_sum,← Finset.sum_mul] at hp
    refine hp.trans (hw.mono ?_)
    rw [sq]
    exact mul_le_mul
      (Finset.sum_le_sum_of_subset_of_nonneg hE (fun x hx _ => hw.nonneg x hx))
      (Finset.sum_le_sum_of_subset_of_nonneg hF (fun x hx _ => hw.nonneg x hx))
      (Finset.sum_nonneg fun y hy => hw.nonneg y (hF hy)) hz
  have hn : 0 ≤ W (Z^2) := (map_zero W).symm.le.trans (hw.mono (by rw [sq]; exact mul_nonneg hz hz))
  refine (pow_le_pow_left₀ (le_max_left _ _) (max_le hn ht) 2).trans
    ((square_le hw.mono hz hM hm).trans (mul_le_mul_of_nonneg_left ?_ hM.le))
  rw [show Z = ∑ x ∈ S, w x from rfl,map_sum]
  exact Finset.sum_le_sum hw.one

theorem lower_limit (hν : IsFreeBoundaryState betaChi ν)
    (hE : E ⊆ S) (hF : F ⊆ S) (hM : 0 < M)
    (h : ∀ᶠ r : ℕ in atTop, Cubic (freeLaw betaChi (box r)) b E F S M) :
    (max 0 (secondSum ν b E F))^2 ≤ M * ∑ x ∈ S, first ν b x := by
  have ht := tendsto_finsetSum E fun x _ =>
    tendsto_finsetSum F fun y _ => (tendsto_second hν b x y).div_const 2
  have hs := tendsto_finsetSum S fun x _ => tendsto_first hν b x
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.max ht).pow 2)
    (hs.const_mul M) (h.mono fun _ hr => lower_square hE hF hM hr)

theorem visit_sum (hν : IsFreeBoundaryState betaChi ν) (b : Site) (S : Finset Site) :
    (∑ x ∈ S, first ν b x) * (2 * twoPoint ν b) =
      ∑ x ∈ S, Arm.visitMoment ν x b := by
  have hp := twoPoint_pos hν b
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [first,← twoPoint_eq]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end
