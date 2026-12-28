module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Pack

/-!
# A four-segment lattice path around a stationary group

Each displacement is allowed to end in an interval of length two
observation radii. The path first goes outwards, then diagonally,
transversely and finally back along the opposite face diagonal.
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

/-- Allowed signed integer displacement on one segment. -/
structure Range (n q : ℕ) (a : ℤ) : Prop where
  low : ((q*n:ℕ):ℤ) - 2*n ≤ a
  high : a ≤ ((q*n:ℕ):ℤ)

variable {n L q : ℕ} {a b c d : ℤ} {i j : Fin 3}

theorem stride_ge (L : ℕ) : 256 ≤ stride L :=
  Nat.le_mul_of_pos_right _ (by omega)

theorem Range.box_step (ha : Range n q a) (hq : 2 ≤ q) (N : Normal) :
    a • N.v ∈ box (q*n) := by
  have hz : 2*n ≤ q*n := Nat.mul_le_mul_right _ hq
  have ha' : 0 ≤ a := by have := ha.low; omega
  rw [mem_box_norm, ← dist_zero_right, N.dist_zsmul_v, abs_of_nonneg (by exact_mod_cast ha')]
  exact_mod_cast ha.high

theorem box_add {x y : Site} {l r : ℕ} (hx : x ∈ box (l*n)) (hy : y ∈ box (r*n)) :
    x + y ∈ box ((l+r)*n) := by
  rw [mem_box_norm, add_mul, Nat.cast_add]
  exact (norm_add_le x y).trans (add_le_add (mem_box_norm.mp hx) (mem_box_norm.mp hy))

theorem raise_box {x : Site} {l r : ℕ} (hx : x ∈ box (l*n)) (hl : l ≤ r) :
    x ∈ box (r*n) :=
  mem_box_norm.mpr ((mem_box_norm.mp hx).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hl)))

def plus (hij : i ≠ j) := Normal.diag i j hij 1 (.inl rfl)

def back (hij : i ≠ j) := Normal.diag j i hij.symm (-1) (.inr rfl)

def first (i : Fin 3) (a : ℤ) : Site := a • (Normal.axis i).v

def second (hij : i ≠ j) (a b : ℤ) : Site := b • (plus hij).v + first i a

def third (hij : i ≠ j) (a b c : ℤ) : Site :=
  c • (Normal.axis j).v + second hij a b

def fourth (hij : i ≠ j) (a b c d : ℤ) : Site := d • (back hij).v + third hij a b c

theorem first_box (i : Fin 3) (ha : Range n (stride L) a) :
    first i a ∈ box (stride L*n) :=
  ha.box_step (by have := stride_ge L; omega) _

theorem second_box (hij : i ≠ j) (ha : Range n (stride L) a)
    (hb : Range n (4*stride L) b) : second hij a b ∈ box (5*stride L*n) :=
  raise_box (box_add (hb.box_step (by have := stride_ge L; omega) (plus hij)) (first_box i ha))
    (by omega)

theorem third_box (hij : i ≠ j) (ha : Range n (stride L) a)
    (hb : Range n (4*stride L) b) (hc : Range n (6*stride L) c) :
    third hij a b c ∈ box (11*stride L*n) :=
  raise_box (box_add (hc.box_step (by have := stride_ge L; omega) (Normal.axis j))
    (second_box hij ha hb)) (by omega)

theorem fourth_box (hij : i ≠ j) (ha : Range n (stride L) a)
    (hb : Range n (4*stride L) b) (hc : Range n (6*stride L) c)
    (hd : Range n (8*stride L) d) : fourth hij a b c d ∈ box (travel L*n) :=
  raise_box (box_add (hd.box_step (by have := stride_ge L; omega) (back hij))
    (third_box hij ha hb hc)) (by unfold travel; omega)

theorem plus_first (hij : i ≠ j) (a : ℤ) : (plus hij).ht (first i a) = a := by
  simp [plus,first,hij.symm]

theorem axis_second (hij : i ≠ j) (a b : ℤ) :
    (Normal.axis j).ht (second hij a b) = 2*b := by
  simp [plus,second,first,hij.symm]

theorem back_third (hij : i ≠ j) (a b c : ℤ) :
    (back hij).ht (third hij a b c) = c - a := by
  simp [back,third,second,plus,first,hij,hij.symm]
  ring

theorem fourth_axis (hij : i ≠ j) (a b c d : ℤ) :
    fourth hij a b c d i = a + b - d := by
  simp [fourth,back,third,second,plus,first,hij]
  ring

theorem fourth_below (hij : i ≠ j) (ha : Range n (stride L) a)
    (hb : Range n (4*stride L) b) (hd : Range n (8*stride L) d) (c : ℤ) :
    fourth hij a b c d i ≤ -(((2*L+8)*n:ℕ):ℤ) := by
  rw [fourth_axis]
  have h₁ := ha.high
  have h₂ := hb.high
  have h₄ := hd.low
  simp only [stride, Nat.mul_assoc, Nat.add_mul, one_mul] at h₁ h₂ h₄ ⊢
  omega

end Move

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
