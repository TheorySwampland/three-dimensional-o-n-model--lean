module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position.Depth

/-! A vacant grid coordinate gives a physical slab wider than all the shifts. Exceptional marks are excluded at both reflected normal locations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position

open Finset

open Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {ρ u : ℕ} {c : Fin 3}

def room (K : ℕ) (b : ℝ) := 30000000 * (K + ⌈b⌉₊ + 1)

def gap (W u : ℕ) := W * u

theorem room_scale (h : room K b ≤ u) (W : ℕ) :
    100*(W:ℤ) ≤ gap W u ∧
    100*(W + (⌈b⌉₊:ℤ)*W) ≤ gap W u ∧
    100*((8*(K:ℤ)+2)*W) ≤ gap W u := by
  unfold room at h
  have he : 30000000 * ((K:ℤ) + ⌈b⌉₊ + 1) ≤ u := by exact_mod_cast h
  have h' := mul_le_mul_of_nonneg_right he (Int.natCast_nonneg W)
  have h₁ : 0 ≤ (K:ℤ)*W := by positivity
  have h₂ : 0 ≤ (⌈b⌉₊:ℤ)*W := by positivity
  simp only [gap,Nat.cast_mul]
  constructor
  · linarith
  constructor <;> linarith

theorem room_size (h : room K b ≤ u) (W : ℕ) :
    Source.gain * (8*W*K:ℕ) ≤ (gap W u:ℝ) := by
  unfold Source.gain gap
  unfold room at h
  have hu : 2654208 * (8*W*K) ≤ W*u := by
    calc
      _ = W * (21233664*K) := by ring
      _ ≤ _ := Nat.mul_le_mul_left W (by omega)
  exact_mod_cast hu

def project (ξ : Tag f n → Site) (c : Fin 3) (a : Tag f n) (t : Bool) :=
  if t then ξ a c - ξ a 0 else ξ a c + ξ a 0

structure Vacant (A : Layout B f) (D : Finset (Tag f n)) (ξ : Tag f n → Site)
    (c : Fin 3) (u : ℕ) (a : Tag f n) : Prop where
  inside : a ∈ D
  ordinary : a ∉ A.except n
  plain : ∀ j ∈ D, j ≠ a → 4*(u:ℤ) ≤ |ξ a c - ξ j c|
  back : ∀ j ∈ D ∩ A.except n, ∀ t : Bool, 4*(u:ℤ) ≤ |ξ a c - project ξ c j t|

theorem physical (W : ℕ) {x y : ℤ} (h : 4*(u:ℤ) ≤ |x-y|) :
    4*(gap W u:ℤ) ≤ |(W:ℤ)*x - W*y| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (Int.natCast_nonneg W), gap, Nat.cast_mul,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem Base.tangent (hz : Base A K W r D ξ z) (h : A.Good g W R k K ε b)
    (hw : 1 ≤ W) (hu : room K b ≤ u) (hc : c ≠ 0)
    {a : Tag f n} (ha : a ∈ D) (t : Bool) :
    100 * |point z a t c - W * ξ a c| ≤ (gap W u:ℤ) := by
  have he := hz.distance h hw ha t c
  rw [normal_eq _ hc,zero_add] at he
  obtain ⟨h₀,h₁,_⟩ := room_scale hu W
  split at he
  · omega
  · have h₂ : 200*(W:ℤ) ≤ gap W u :=
      (show 200*(W:ℤ) ≤ 100*((8*(K:ℤ)+2)*W) by nlinarith).trans (room_scale hu W).2.2
    omega

theorem Base.coarse_tangent (hz : Base A K W r D ξ z) (h : A.Good g W R k K ε b)
    (hw : 1 ≤ W) (hc : c ≠ 0) {j : Fin n} (ha : Sum.inr j ∈ D) (t : Bool) :
    |point z (.inr j) t c - W * ξ (.inr j) c| ≤ 2*(W:ℤ) := by
  have he := hz.distance h hw ha t c
  rw [normal_eq _ hc,zero_add,ite_eq_right (by simp [Layout.except])] at he
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position
end
