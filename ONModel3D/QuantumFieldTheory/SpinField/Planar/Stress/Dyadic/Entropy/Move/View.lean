module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Path

/-!
# Two integer mirrors for each stage

The transverse detour leaves a full observation radius available for
the three later extensions. Only the first extension can be short.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState shift translate)
open scoped Topology

namespace Move

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open WallGate

def wall (L : ℕ) := 2*(L+1)+3

structure View (L n m p : ℕ) (A B : Set Site) (v : Site) (N : Normal) : Prop where
  cubic : Cubic N
  inside : v ∈ box (travel L * n)
  levels : ∃ h : ℤ, |h| ≤ ((wall L * n : ℕ) : ℤ) ∧
    |h - 2*p| ≤ ((wall L * n : ℕ) : ℤ) ∧
    (∀ x ∈ A, h + m ≤ N.ht (v+x)) ∧ (∀ y ∈ B, N.ht y ≤ h - 2*p - m)

variable {n m p L : ℕ} {i j : Fin 3} {A B : Set Site} {v : Site} {N : Normal}
    {a b c : ℤ}

theorem box_height {x : Site} {r : ℕ} (N : Normal) (hx : x ∈ box r) :
    |N.ht x| ≤ 2 * (r : ℤ) := by
  have he := N.bound x
  rw [dist_zero_right] at he
  exact_mod_cast he.trans (mul_le_mul_of_nonneg_left (mem_box_norm.mp hx) zero_le_two)

theorem view_start (i : Fin 3) (hmp : m ≤ p) (hpn : p ≤ n)
    (hb : |b| ≤ ((L*n:ℕ):ℤ)) (ha : ∀ x ∈ A, b + 4*p ≤ x i)
    (hy : ∀ y ∈ B, y i ≤ b) :
    View L n m p A B 0 (Normal.axis i) := by
  have hb' := abs_le.mp hb
  refine ⟨cubic_axis i, by rw [mem_box_norm, norm_zero]; positivity, 2*b+4*p, ?_, ?_, ?_, ?_⟩
  · simp only [wall, Nat.add_mul, Nat.mul_assoc, one_mul, abs_le]
    omega
  · simp only [wall, Nat.add_mul, Nat.mul_assoc, one_mul, abs_le]
    omega
  · intro x hx
    have := ha x hx
    rw [zero_add,Normal.axis_ht]
    omega
  · intro y hy'
    have := hy y hy'
    rw [Normal.axis_ht]
    omega

theorem view_outer (hmn : m ≤ n) (hA : A ⊆ box ((L+1)*n)) (hB : B ⊆ box ((L+1)*n))
    (hc : Cubic N) (hv : v ∈ box (travel L * n))
    (ht : 4 * (((L+1)*n:ℕ):ℤ) + 4*n ≤ N.ht v) : View L n m n A B v N := by
  let h := (2 * (((L+1)*n:ℕ):ℤ) + 3*n)
  refine ⟨hc,hv,h,?_,?_,?_,?_⟩
  · unfold h
    simp only [wall, Nat.add_mul, Nat.mul_assoc, one_mul, abs_le]
    omega
  · unfold h
    simp only [wall, Nat.add_mul, Nat.mul_assoc, one_mul, abs_le]
    omega
  · intro x hx
    have := abs_le.mp (box_height N (hA hx))
    rw [map_add]
    unfold h
    omega
  · intro y hy
    have := abs_le.mp (box_height N (hB hy))
    unfold h
    omega

theorem view_plus (hij : i ≠ j) (hmn : m ≤ n) (hA : A ⊆ box ((L+1)*n))
    (hB : B ⊆ box ((L+1)*n)) (ha : Range n (stride L) a) :
    View L n m n A B (first i a) (plus hij) := by
  apply view_outer (N := plus hij) hmn hA hB (cubic_diag hij (.inl rfl))
    (raise_box (first_box i ha) (by unfold travel; omega))
  rw [plus_first]
  have h := ha.low
  simp only [stride, Nat.mul_assoc, Nat.add_mul, one_mul] at h ⊢
  omega

theorem view_axis (hij : i ≠ j) (hmn : m ≤ n) (hA : A ⊆ box ((L+1)*n))
    (hB : B ⊆ box ((L+1)*n)) (ha : Range n (stride L) a) (hb : Range n (4*stride L) b) :
    View L n m n A B (second hij a b) (Normal.axis j) := by
  apply view_outer hmn hA hB (cubic_axis j)
    (raise_box (second_box hij ha hb) (by unfold travel; omega))
  rw [axis_second]
  have h := hb.low
  simp only [stride, Nat.mul_assoc, Nat.add_mul, one_mul] at h ⊢
  omega

theorem view_back (hij : i ≠ j) (hmn : m ≤ n) (hA : A ⊆ box ((L+1)*n))
    (hB : B ⊆ box ((L+1)*n)) (ha : Range n (stride L) a)
    (hb : Range n (4*stride L) b) (hc : Range n (6*stride L) c) :
    View L n m n A B (third hij a b c) (back hij) := by
  apply view_outer (N := back hij) hmn hA hB (cubic_diag hij.symm (.inr rfl))
    (raise_box (third_box hij ha hb hc) (by unfold travel; omega))
  rw [back_third]
  have h := hc.low
  have h' := ha.high
  simp only [stride, Nat.mul_assoc, Nat.add_mul, one_mul] at h h' ⊢
  omega

end Move

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
