module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Cauchy

/-!
# Geometry of the successive axis reflections

The first two pairs have clearance proportional to the strip width.
For the last pair the whole inner box supplies the clearance.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold

open Critical Filter NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate Move
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}
  {K T : Type} {L J n m k d : ℕ} {i : Fin 3} {v : Site}

structure Scale (n k m : ℕ) : Prop where
  wide : 64 ≤ m
  narrow : 8*m ≤ n
  inner : n ≤ 2*k
  outer : k ≤ n

/-- Front and rear faces and the projections on all earlier active axes. -/
structure Shape (P : Family (Panel K d)) (L n k m : ℕ) : Prop where
  good : P.Good L n m
  pos : ∀ a, ∀ j : Axes d, ∀ x ∈ P.sites (a,j,true), 4*(k : ℤ) ≤ x j.val
  neg : ∀ a, ∀ j : Axes d, ∀ x ∈ P.sites (a,j,false), x j.val ≤ -(4*(k : ℤ))
  prev : ∀ t, ∀ x ∈ P.sites t, ∀ l : Fin 3, d ≤ l.val → l < t.2.1.val →
    |x l| + 4*(m : ℤ) ≤ 4*k

def gap (n m : ℕ) (i : Fin 3) := if i.val = 2 then n/8 else m

def top (k p : ℕ) : ℤ := 4*k - 4*(p : ℤ)

def plane (k m : ℕ) : ℤ := -(8*(k : ℤ)) + 4*m

theorem Scale.gap_ge (a : Scale n k m) (i : Fin 3) : m ≤ gap n m i := by
  have := a.narrow
  unfold gap
  split <;> omega

theorem Scale.gap_le (a : Scale n k m) (i : Fin 3) : 8 * gap n m i ≤ n := by
  have := a.narrow
  unfold gap
  split <;> omega

theorem Scale.plane_le (a : Scale n k m) : |plane k m| ≤ ((8*n : ℕ) : ℤ) := by
  have := a.outer
  have := a.narrow
  unfold plane
  rw [abs_le]
  omega

theorem Scale.box_top (a : Scale n k m) (i : Fin 3) :
    ∀ x ∈ box n, x i ≤ top k (gap n m i) := by
  intro x hx
  have := (Pressure.box_mem_iff _ _).mp hx i
  have := a.gap_le i
  have := a.inner
  unfold top
  omega

theorem Scale.box_plane (a : Scale n k m) (i : Fin 3) :
    ∀ x ∈ box n, plane k m ≤ (Normal.axis i).ht x := by
  intro x hx
  have := (Pressure.box_mem_iff _ _).mp hx i
  have := a.narrow
  have := a.inner
  unfold plane
  rw [Normal.axis_ht]
  omega

theorem Scale.top_le (a : Scale n k m) (i : Fin 3) (hL : 4 ≤ L) :
    |top k (gap n m i)| ≤ ((L*n : ℕ) : ℤ) := by
  have := a.outer
  have := a.gap_le i
  have := Nat.mul_le_mul_right n hL
  unfold top
  rw [abs_le]
  omega

variable {P : Family (Panel K i.val)}

theorem Shape.high (h : Shape P L n k m) :
    ∀ a, ∀ x ∈ (faceEnd P true).sites a,
      top k (gap n m i) + 4*(gap n m i : ℤ) ≤ x i := by
  intro a x hx
  rw [top, sub_add_cancel]
  exact h.pos a ⟨i, le_rfl⟩ _ hx

theorem Shape.tail_gap (h : Shape P L n k m) :
    ∀ a, ∀ x ∈ (tailGroup P).sites a, |x i| + 4*(m : ℤ) ≤ 4*k := by
  intro a x hx
  exact h.prev (later i a) x hx i le_rfl a.2.1.property

theorem Shape.fixed (h : Shape P L n k m) (a : Scale n k m) :
    ∀ b, ∀ x ∈ (fixedGroup P).sites b, x i ≤ top k (gap n m i) := by
  rintro (b|b) x hx
  · have hh : x i ≤ -(4*(k : ℤ)) := h.neg b ⟨i, le_rfl⟩ x hx
    have := a.inner
    have := a.gap_le i
    unfold top
    omega
  · have hh := h.tail_gap b x hx
    have := b.2.1.property
    have hi : i.val ≠ 2 := by omega
    rw [top, gap, ite_eq_right hi]
    have := le_abs_self (x i)
    omega

theorem Shape.tail_high (h : Shape P L n k m) :
    ∀ a, ∀ x ∈ (tailGroup P).sites a, plane k m + m ≤ (Normal.axis i).ht x := by
  intro a x hx
  have := h.tail_gap a x hx
  have := neg_le_abs (x i)
  rw [Normal.axis_ht, plane]
  omega

theorem Shape.low (h : Shape P L n k m) :
    ∀ a, ∀ x ∈ (faceEnd P false).sites a, x i ≤ -(4*(k : ℤ)) :=
  fun a _ hx => h.neg a ⟨i,le_rfl⟩ _ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold
end
