module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Sort

/-! The mixed sum used on one side of the mirror. Integrate coarse coordinates in absolute
value, then take the square norm in the fine coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed

open Finset
open Table.Partition (size size_sq size_nonneg size_sum abs_sum_le)

variable {α β : Type} [DecidableEq β] {X : Finset α} {p : α → β} {F : α → ℝ}

/-- The absolute sum in one fiber. -/
def fiber (X : Finset α) (p : α → β) (F : α → ℝ) (i : β) : ℝ :=
  ∑ x ∈ X with p x = i, |F x|

/-- The mixed norm of a table on a finite domain. -/
def mass (X : Finset α) (p : α → β) (F : α → ℝ) : ℝ :=
  Real.sqrt (∑ i ∈ X.image p, fiber X p F i ^ 2)

theorem fiber_nonneg (i : β) : 0 ≤ fiber X p F i := sum_nonneg fun _ _ => abs_nonneg _

theorem mass_nonneg (X : Finset α) (p : α → β) (F : α → ℝ) : 0 ≤ mass X p F :=
  Real.sqrt_nonneg _

theorem mass_sq (X : Finset α) (p : α → β) (F : α → ℝ) :
    mass X p F ^ 2 = ∑ i ∈ X.image p, fiber X p F i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem mass_eq_size {Y : Finset β} (h : ∀ x ∈ X, p x ∈ Y) (F : α → ℝ) :
    mass X p F = size (fun i : ↥Y => fiber X p F i) := by
  have h₁ : X.image p ⊆ Y := image_subset_iff.2 h
  rw [mass, Table.Partition.size, sum_coe_sort Y fun i => fiber X p F i ^ 2]
  refine congrArg _ (sum_subset h₁ fun i _ hi => ?_)
  have he : X.filter (fun x => p x = i) = ∅ :=
    filter_eq_empty_iff.2 fun x hx he => hi (mem_image.2 ⟨x,hx,he⟩)
  simp [fiber, he]

/-- Cauchy in each fiber. -/
theorem mass_sq_le {C : ℝ} (F : α → ℝ)
    (hc : ∀ i ∈ X.image p, (#{x ∈ X | p x = i} : ℝ) ≤ C) :
    mass X p F ^ 2 ≤ C * ∑ x ∈ X, F x ^ 2 := by
  rw [mass_sq, ← sum_fiberwise_of_maps_to (g := p) (t := X.image p)
    (fun x hx => mem_image_of_mem p hx), mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := sum_mul_sq_le_sq_mul_sq (X.filter (fun x => p x = i)) (fun _ => (1:ℝ)) fun x => |F x|
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hc i hi) (sum_nonneg fun _ _ => sq_nonneg _))

/-- Two copies have the same fine data and independent coarse data. -/
def copies (X : Finset α) (p : α → β) : Finset (α × α) :=
  (X ×ˢ X).filter fun z => p z.1 = p z.2

theorem mem_copies {z : α × α} :
    z ∈ copies X p ↔ (z.1 ∈ X ∧ z.2 ∈ X) ∧ p z.1 = p z.2 := by
  rw [copies, mem_filter, mem_product]

theorem mass_sq_copies (X : Finset α) (p : α → β) (F : α → ℝ) :
    mass X p F ^ 2 = ∑ z ∈ copies X p, |F z.1| * |F z.2| := by
  rw [mass_sq, copies, sum_filter, sum_product]
  have he (x : α) : ∑ y ∈ X, (if p x = p y then |F x| * |F y| else 0) =
      |F x| * fiber X p F (p x) := by
    rw [fiber, mul_sum, sum_filter]
    exact sum_congr rfl fun y _ => by simp only [eq_comm (a := p x) (b := p y)]
  rw [sum_congr rfl fun x _ => he x, ← sum_fiberwise_of_maps_to (s := X)
    (g := p) (t := X.image p) (fun x hx => mem_image_of_mem p hx)
      (fun x => |F x| * fiber X p F (p x))]
  refine sum_congr rfl fun i _ => ?_
  rw [sq]
  conv_lhs => lhs; unfold fiber
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed
end
