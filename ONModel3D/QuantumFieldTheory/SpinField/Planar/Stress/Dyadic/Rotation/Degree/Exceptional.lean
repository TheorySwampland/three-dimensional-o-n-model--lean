module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Cover

/-! # Exceptional squares and the discrete slope gap -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

open Finset
open scoped Classical

def weight (a c : Field) (z : Node) := |a z| + |c z|

theorem weight_nonneg (a c : Field) (z : Node) : 0 ≤ weight a c z :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

def exceptional (a c : Field) (s : Finset Node) (z : Node) : ℝ :=
  if z ∈ bad (weight a c) s then 1 else 0

theorem exceptional_nonneg (a c : Field) (s : Finset Node) (z : Node) :
    0 ≤ exceptional a c s z := by
  unfold exceptional
  split <;> norm_num

theorem exceptional_sum (a c : Field) (s : Finset Node) :
    (∑ w ∈ s, exceptional a c s w) ≤ 576 * ∑ w ∈ s, weight a c w := by
  have h : bad (weight a c) s ⊆ s := filter_subset _ _
  unfold exceptional
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h, sum_const, nsmul_eq_mul, mul_one]
  exact card_bad _ _ fun w _ => weight_nonneg _ _ w

theorem safe_or_covered (a c : Field) (s : Finset Node) (z : Node) (n : ℕ)
    (hs : square z (8*2^n) ⊆ s) :
    Safe n (smooth dx dx n a) (smooth dy dy n c) z ∨
      blend (dx n) (dy n) (smooth dx dy n (exceptional a c s)) z = 1 := by
  have hn : 0 < (2:ℕ)^n := by positivity
  by_cases h : ((2:ℝ)^n)^2 ≤ mass (weight a c) z (8*2^n)
  · right
    have hh : Heavy (weight a c) s z (8*2^n) := by
      refine ⟨by omega,hs,?_⟩
      push_cast
      unfold mass at h
      linarith only [h]
    rw [← smooth_xy]
    apply smooth_one
    rw [pow_succ, show 4*(2^n*2) = 8*2^n by omega]
    intro w hw
    exact ite_eq_left (hh.subset hw)
  left
  intro w hw
  have hsub : square w (3*2^n) ⊆ square z (8*2^n) := by
    rw [mem_square] at hw
    exact square_le (by omega) (by omega) (by omega) (by omega)
  have hsmall (u v : Axis) (hu : Small u) (hv : Small v) (f : Field)
      (hf : ∀ y, |f y| ≤ weight a c y) : |smooth u v n f w| ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < ((2:ℝ)^n)^2 by positivity)
    rw [mul_one]
    refine (smooth_mass hu hv n f w).trans (le_trans ?_ (not_le.mp h).le)
    exact (sum_le_sum (fun y _ => hf y)).trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => weight_nonneg _ _ y))
  exact ⟨hsmall _ _ small_dx small_dx a (fun _ => le_add_of_nonneg_right (abs_nonneg _)),
    hsmall _ _ small_dy small_dy c (fun _ => le_add_of_nonneg_left (abs_nonneg _))⟩

/-- The integer supporting slopes will force this alternative on the finest grid. -/
def SlopeGap (m c : Field) (z : Node) : Prop :=
  1 / 7 ≤ |m z| + |c z| + |c (z+dx 0)|

theorem terminal {m a c : Field} {z : Node} {s : Finset Node}
    (h : SlopeGap m c z) (hs : square z 2 ⊆ s) :
    score m (exceptional a c s) z = 0 := by
  by_cases hl : 1/14 ≤ |m z|
  · refine max_eq_left ?_
    have he := exceptional_nonneg a c s z
    have hq := sq_le_sq.mpr (show |(1/14 : ℝ)| ≤ |m z| by rwa [abs_of_pos (by norm_num : (0:ℝ) < 1/14)])
    nlinarith only [hq, he]
  have hz : z ∈ square z 2 := mem_square.mpr (by omega)
  have hz' : z+dx 0 ∈ square z 2 := by
    simp only [mem_square, dx, Prod.fst_add, Prod.snd_add, pow_zero]
    omega
  have hn : z ≠ z+dx 0 := by
    intro he
    have := congrArg Prod.fst he
    simp [dx] at this
  have hsub : ({z,z+dx 0} : Finset Node) ⊆ square z 2 :=
    insert_subset hz (singleton_subset_iff.mpr hz')
  have hsum := sum_le_sum_of_subset_of_nonneg hsub
    (f := weight a c) (fun w _ _ => weight_nonneg _ _ w)
  rw [sum_insert (by simpa using hn : z ∉ ({z+dx 0} : Finset Node)), sum_singleton] at hsum
  have hh : Heavy (weight a c) s z 2 := by
    refine ⟨by decide,hs,?_⟩
    unfold SlopeGap at h
    simp only [Nat.cast_ofNat]
    dsimp only [weight] at hsum ⊢
    linarith only [h, hl, hsum, abs_nonneg (a z), abs_nonneg (a (z+dx 0))]
  exact score_zero (ite_eq_left (hh.subset hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
