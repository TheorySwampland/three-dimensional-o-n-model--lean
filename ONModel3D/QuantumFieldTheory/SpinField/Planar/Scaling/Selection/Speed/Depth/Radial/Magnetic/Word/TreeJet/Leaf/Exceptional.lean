module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A union bound for large constant coefficients and one moment bound shared by all positive coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

variable (t : WordJet.Table) {B e W : ℝ}

def discarded (k : ℕ) (r C₀ δ : ℝ) : Finset t.Ω :=
  t.atoms.filter fun x => ∃ i ∈ t.legs, clip k r C₀ δ (t.leg x i).f ≠ (t.leg x i).f

def large (C₀ : ℝ) (x : t.Ω) (i : t.I) : ℝ :=
  if C₀ < |coeff 0 (t.leg x i).f| then 1 else 0

theorem large_nonneg (C₀ : ℝ) (x : t.Ω) (i : t.I) : 0 ≤ large t C₀ x i := by
  unfold large
  split <;> simp

theorem pointwise (hr : 0 ≤ r) (hu : r ≤ 1) (hd : 0 < δ)
    {x : t.Ω} (hx : x ∈ discarded t k r C₀ δ) (d : ℕ) :
    1 ≤ (∑ i ∈ t.legs, large t C₀ x i) + (r/δ)^d * t.size k 1 x ^ d := by
  obtain ⟨i,hi,he⟩ := (mem_filter.mp hx).2
  by_cases h : C₀ < |coeff 0 (t.leg x i).f|
  · have hn := zero_le_one.trans (t.one_le_size k 1 x)
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (ite_eq_left h : large t C₀ x i = 1).symm.trans_le
      (single_le_sum (f := large t C₀ x) (fun j _ => large_nonneg ..) hi)
  have hu' : testNorm k 1 (t.leg x i).f ≤ t.size k 1 x := by
    simpa only [testNorm,one_pow] using Leg.size_f (t.leg_size k 1 x hi)
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => large_nonneg ..) ?_
  refine (positive_tail (v := (t.leg x i).f) hr hu hd ?_ d).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg ..) hu' d) (by positivity))
  exact fun h' => he (ite_eq_left ⟨not_lt.mp h,h'⟩)

theorem mass_bound (hr : 0 ≤ r) (hu : r ≤ 1) (hd : 0 < δ)
    (hp : ∀ i ∈ t.legs, ∑ x ∈ t.atoms, t.q x * large t C₀ x i ≤ y) (d : ℕ) :
    ∑ x ∈ discarded t k r C₀ δ, t.q x ≤ t.legs.card * y + (r/δ)^d * t.moment k 1 d := by
  have h : discarded t k r C₀ δ ⊆ t.atoms := filter_subset _ _
  let g := fun x => (∑ i ∈ t.legs, large t C₀ x i) + (r/δ)^d * t.size k 1 x ^ d
  refine (sum_le_sum (s := discarded t k r C₀ δ) (g := fun x => t.q x * g x)
    (fun x hx => le_mul_of_one_le_right (t.q_nonneg _ (h hx)) (pointwise t hr hu hd hx d))).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg h fun x hx _ => mul_nonneg (t.q_nonneg _ hx) ?_).trans ?_
  · have hn := zero_le_one.trans (t.one_le_size k 1 x)
    exact add_nonneg (sum_nonneg fun _ _ => large_nonneg ..) (by positivity)
  unfold g
  simp only [mul_add,sum_add_distrib,mul_sum,mul_left_comm (t.q _) ((r/δ)^d)]
  rw [sum_comm]
  refine add_le_add ?_ ?_
  · simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hp
  rw [WordJet.Table.moment,mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
