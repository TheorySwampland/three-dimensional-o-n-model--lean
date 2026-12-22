module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Scale

/-! The final wave table is kept fixed during the crossing count.
An entering lattice step has Euclidean length one even when the
previous height is very close to the threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing

open Bridge Budget Threshold
open scoped ENNReal

def Profile (f : Site → ℝ) (R : ℕ) (U : ℝ) : Prop :=
  (∀ x : Site, |f x - (x 0:ℝ)| < R / 8) ∧
    ∀ x : Site, ∀ j, |f (x + Pi.single j 1) - f x| ≤ U

theorem unit_edge (x : Site) (j : Fin 3) :
    ‖point (x + Pi.single j 1) - point x‖ = 1 := by
  have he : point (x + Pi.single j 1) - point x = EuclideanSpace.single j 1 := by
    ext i
    by_cases h : i = j
    · subst i
      simp [point]
    · simp [point,h]
  simp [he,EuclideanSpace.single,PiLp.norm_single]

theorem wave_profile {X : ℕ → ℝ} {η δ : ℝ} {k₀ k J N : ℕ} {L : List Segment}
    (hL : Admissible X η k₀ k J N L) (hδ : 0 ≤ δ)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hsmall : 24 * (δ + 1 / (k₀:ℝ)^2) < 1/8)
    (ω : ℕ → Wave.Coeff) :
    Profile (fun x => Wave.height ω δ k₀ k L (point x)) (2^N) (Wave.U δ k₀ L) := by
  constructor
  · intro x
    rw [Nat.cast_pow,Nat.cast_two]
    exact Wave.height_sub_lt ω hL hδ hk₀ hk hsmall (point x)
  · intro x j
    exact (Wave.height_lipschitz ω hδ k₀ hk L _ _).trans_eq
      (by rw [unit_edge,mul_one])

variable {Λ : Finset Site} {D R L : ℕ} {U : ℝ} {f : Site → ℝ}
  {a b i j : ↥Λ}

local notation "g" => freeGraph betaChi_pos.le Λ

theorem Profile.start (h : Profile f R U) (hD : 2 ≤ D)
    (ha : a.val = -pole D R) : f a.val < 0 := by
  have hp := (abs_lt.mp (h.1 a.val)).2
  rw [ha,Pi.neg_apply,pole,Pi.single_eq_same,Int.cast_neg,Int.cast_natCast] at hp
  rw [ha,pole]
  have ht : (2:ℝ)*R ≤ (↑(D*R:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul_right R hD
  linarith only [hp,ht,Nat.cast_nonneg (α := ℝ) R]

theorem Profile.opposite (h : Profile f R U) (hD : 2 ≤ D)
    (hb : b.val = pole D R) : (R:ℝ)/4 ≤ f b.val := by
  have hp := (abs_lt.mp (h.1 b.val)).1
  rw [hb,pole,Pi.single_eq_same,Int.cast_natCast] at hp
  rw [hb,pole]
  have ht : (2:ℝ)*R ≤ (↑(D*R:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul_right R hD
  linarith only [hp,ht,Nat.cast_nonneg (α := ℝ) R]

theorem Profile.step (h : Profile f R U) (hij : (g).jump i j ≠ 0) :
    f j.val ≤ f i.val + U := by
  obtain ⟨k,hk|hk⟩ := freeGraph_jump _ _ hij
  · rw [hk]
    linarith only [(abs_le.mp (h.2 i.val k)).2]
  · rw [hk]
    linarith only [(abs_le.mp (h.2 j.val k)).1]

theorem Profile.crosses (h : Profile f R U) (hR : 2 ≤ R)
    (hj : j.val ∈ box (L*R)) (hj' : 0 ≤ f j.val)
    (hi : f i.val < (R:ℝ)/4) (hij : (g).jump i j ≠ 0) : j ∈ ends Λ L R := by
  have hr : (2:ℝ) ≤ R := by exact_mod_cast hR
  have ht : (j.val 0:ℤ) ≤ i.val 0 + 1 := by
    obtain ⟨k,hk|hk⟩ := freeGraph_jump _ _ hij
    · rw [hk,Pi.add_apply,Pi.single_apply]; split <;> omega
    · rw [hk,Pi.add_apply,Pi.single_apply]; split <;> omega
  have ht' : (j.val 0:ℝ) ≤ (i.val 0:ℝ) + 1 := by exact_mod_cast ht
  apply window_of_box hj
  constructor
  · have h0 : -(R:ℝ) ≤ (j.val 0:ℝ) := by linarith only [hr,hj',(abs_lt.mp (h.1 j.val)).2]
    exact_mod_cast h0
  · have h1 : (j.val 0:ℝ) < R := by linarith only [hr,ht',hi,(abs_lt.mp (h.1 i.val)).1]
    exact_mod_cast h1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing
end
