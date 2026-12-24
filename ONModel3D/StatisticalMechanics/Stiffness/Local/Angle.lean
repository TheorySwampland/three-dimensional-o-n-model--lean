module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Scaled
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! Quadrant angles of a finite ferromagnet with spins `(σ_i cos t_i, τ_i sin t_i)`
and fields `ℓ_i`, `r_i` along the two axes. Given the angles the two families
of signs are independent Ising models. The weight of the angles is the product
of the two partition functions. It satisfies the lattice condition, the first
means decrease and the second means increase in every angle. The torque of a
common rotation is the divergence of the product of the two means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical

variable {V : Type} [Fintype V] {J : V → V → ℝ} {ℓ r : V → ℝ}

/-- Lengths along the first axis. -/
def cosines (t : V → ℝ) (i : V) : ℝ := Real.cos (t i)

/-- Lengths along the second axis. -/
def sines (t : V → ℝ) (i : V) : ℝ := Real.sin (t i)

/-- Mean of the first sign given the angles. -/
def firstMean (J : V → V → ℝ) (ℓ t : V → ℝ) (i : V) : ℝ :=
  mean (scaled J (cosines t)) (scaledField ℓ (cosines t)) i

/-- Mean of the second sign given the angles. -/
def secondMean (J : V → V → ℝ) (r t : V → ℝ) (i : V) : ℝ :=
  mean (scaled J (sines t)) (scaledField r (sines t)) i

/-- The weight of the angles after summation over both signs. -/
def angleWeight (J : V → V → ℝ) (ℓ r t : V → ℝ) : ℝ :=
  part (scaled J (cosines t)) (scaledField ℓ (cosines t)) *
    part (scaled J (sines t)) (scaledField r (sines t))

/-- The mean torque of the fields under a common rotation. -/
def torque (J : V → V → ℝ) (ℓ r t : V → ℝ) : ℝ :=
  ∑ j, (ℓ j * sines t j * secondMean J r t j - r j * cosines t j * firstMean J ℓ t j)

/-- The cube of quadrant angles. -/
def quadrants (V : Type) : Set (V → ℝ) := Set.Icc 0 fun _ => Real.pi / 2

theorem angleWeight_pos (J : V → V → ℝ) (ℓ r t : V → ℝ) : 0 < angleWeight J ℓ r t :=
  mul_pos (part_pos _ _) (part_pos _ _)

omit [Fintype V] in
theorem cosines_nonneg {t : V → ℝ} (ht : t ∈ quadrants V) (i : V) : 0 ≤ cosines t i :=
  Real.cos_nonneg_of_mem_Icc ⟨by have := ht.1 i; have := Real.pi_pos; simp at *; linarith, ht.2 i⟩

omit [Fintype V] in
theorem sines_nonneg {t : V → ℝ} (ht : t ∈ quadrants V) (i : V) : 0 ≤ sines t i :=
  Real.sin_nonneg_of_mem_Icc ⟨ht.1 i, (ht.2 i).trans (by linarith [Real.pi_pos])⟩

omit [Fintype V] in
theorem cosines_anti {s t : V → ℝ} (hs : s ∈ quadrants V) (ht : t ∈ quadrants V) (h : s ≤ t)
    (i : V) : cosines t i ≤ cosines s i :=
  Real.cos_le_cos_of_nonneg_of_le_pi (hs.1 i) ((ht.2 i).trans (by linarith [Real.pi_pos])) (h i)

omit [Fintype V] in
theorem sines_mono {s t : V → ℝ} (hs : s ∈ quadrants V) (ht : t ∈ quadrants V) (h : s ≤ t)
    (i : V) : sines s i ≤ sines t i :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by
    have h1 := hs.1 i
    have h2 := Real.pi_pos
    simp only [Pi.zero_apply] at h1
    linarith) (ht.2 i) (h i)

/-- The first means decrease in every angle. -/
theorem firstMean_anti (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i) {s t : V → ℝ}
    (hs : s ∈ quadrants V) (ht : t ∈ quadrants V) (h : s ≤ t) (i : V) :
    firstMean J ℓ t i ≤ firstMean J ℓ s i :=
  mean_mono_all (scaled_nonneg hJ (cosines_nonneg ht)) (scaledField_nonneg hℓ (cosines_nonneg ht))
    (scaled_mono hJ (cosines_nonneg ht) (cosines_anti hs ht h))
    (scaledField_mono hℓ (cosines_anti hs ht h)) i

/-- The second means increase in every angle. -/
theorem secondMean_mono (hJ : ∀ i j, 0 ≤ J i j) (hr : ∀ i, 0 ≤ r i) {s t : V → ℝ}
    (hs : s ∈ quadrants V) (ht : t ∈ quadrants V) (h : s ≤ t) (i : V) :
    secondMean J r s i ≤ secondMean J r t i :=
  mean_mono_all (scaled_nonneg hJ (sines_nonneg hs)) (scaledField_nonneg hr (sines_nonneg hs))
    (scaled_mono hJ (sines_nonneg hs) (sines_mono hs ht h))
    (scaledField_mono hr (sines_mono hs ht h)) i

omit [Fintype V] in
theorem inf_quadrants {s t : V → ℝ} (hs : s ∈ quadrants V) (ht : t ∈ quadrants V) :
    s ⊓ t ∈ quadrants V := ⟨le_inf hs.1 ht.1, inf_le_left.trans hs.2⟩

omit [Fintype V] in
theorem sup_quadrants {s t : V → ℝ} (hs : s ∈ quadrants V) (ht : t ∈ quadrants V) :
    s ⊔ t ∈ quadrants V := ⟨hs.1.trans le_sup_left, sup_le hs.2 ht.2⟩

/-- The weight of the angles satisfies the lattice condition. -/
theorem angleWeight_lattice (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i) (hr : ∀ i, 0 ≤ r i)
    {s t : V → ℝ} (hs : s ∈ quadrants V) (ht : t ∈ quadrants V) :
    angleWeight J ℓ r s * angleWeight J ℓ r t ≤
      angleWeight J ℓ r (s ⊓ t) * angleWeight J ℓ r (s ⊔ t) := by
  have hi := inf_quadrants hs ht
  have hu := sup_quadrants hs ht
  have choice (i : V) : ((s ⊓ t) i = s i ∧ (s ⊔ t) i = t i) ∨
      ((s ⊓ t) i = t i ∧ (s ⊔ t) i = s i) := by
    rcases le_total (s i) (t i) with h | h
    · exact .inl ⟨inf_eq_left.mpr h, sup_eq_right.mpr h⟩
    · exact .inr ⟨inf_eq_right.mpr h, sup_eq_left.mpr h⟩
  have c1 : cosines s ⊓ cosines t = cosines (s ⊔ t) := funext fun i => by
    refine le_antisymm ?_ (le_inf (cosines_anti hs hu le_sup_left i)
      (cosines_anti ht hu le_sup_right i))
    rcases choice i with h | h
    · simp only [cosines, h.2, Pi.inf_apply, inf_le_right]
    · simp only [cosines, h.2, Pi.inf_apply, inf_le_left]
  have c2 : cosines s ⊔ cosines t = cosines (s ⊓ t) := funext fun i => by
    refine le_antisymm (sup_le (cosines_anti hi hs inf_le_left i)
      (cosines_anti hi ht inf_le_right i)) ?_
    rcases choice i with h | h
    · simp only [cosines, h.1, Pi.sup_apply, le_sup_left]
    · simp only [cosines, h.1, Pi.sup_apply, le_sup_right]
  have s1 : sines s ⊓ sines t = sines (s ⊓ t) := funext fun i => by
    refine le_antisymm ?_ (le_inf (sines_mono hi hs inf_le_left i)
      (sines_mono hi ht inf_le_right i))
    rcases choice i with h | h
    · simp only [sines, h.1, Pi.inf_apply, inf_le_left]
    · simp only [sines, h.1, Pi.inf_apply, inf_le_right]
  have s2 : sines s ⊔ sines t = sines (s ⊔ t) := funext fun i => by
    refine le_antisymm (sup_le (sines_mono hs hu le_sup_left i)
      (sines_mono ht hu le_sup_right i)) ?_
    rcases choice i with h | h
    · simp only [sines, h.2, Pi.sup_apply, le_sup_right]
    · simp only [sines, h.2, Pi.sup_apply, le_sup_left]
  have h1 := part_scaled_lattice hJ hℓ (cosines_nonneg hs) (cosines_nonneg ht)
  have h2 := part_scaled_lattice hJ hr (sines_nonneg hs) (sines_nonneg ht)
  rw [c1, c2] at h1
  rw [s1, s2] at h2
  simp only [angleWeight]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (part (scaled J (cosines (s ⊓ t))) _),
    mul_comm (part (scaled J (cosines (s ⊓ t))) _)]
  exact mul_le_mul h1 h2 (mul_pos (part_pos _ _) (part_pos _ _)).le
    (mul_pos (part_pos _ _) (part_pos _ _)).le

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
