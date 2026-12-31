module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Touch.Sum
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cost.Edge
import Mathlib.Tactic

/-! Flipping an exterior component which has reached the terminal shell
can change a crossing bond by at most twice its coupling. The bound
counts distinct exterior neighbours in contact with that shell. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Touch

open FixedCenter.Large.Sign (flip flip_hidden unit_one)
open ShortArm.Flag (axis hit Bond)
open ShortArm.Cross (crossing)

variable {N : ℕ+} {β : ℝ} {R r : ℕ} {D : Finset Bond} {s : ↥(box R) → ℤˣ}

private theorem fixed (a : Fin N) (σ : Pattern N (box R)) {x : Site}
    (hs : ∀ h : x ∈ box R, s ⟨x,h⟩ = 1) : axis a (flip a s σ) x = axis a σ x := by
  by_cases hx : x ∈ box R
  · rw [axis,axis,dite_eq_left hx,dite_eq_left hx,flip_hidden,hs hx,unit_one,one_mul]
  rw [axis,axis,dite_eq_right hx,dite_eq_right hx]

theorem cost (hβ : 0 ≤ β) (a : Fin N)
    (hi : ∀ x : ↥(box R), x.val ∈ box r → s x = 1)
    (hs : ∀ x : ↥(box R), ¬hit D x.val (Wire.wall R) → s x = 1)
    (σ : Pattern N (box R)) :
    |crossing β a (box r) (flip a s σ) - crossing β a (box r) σ| ≤
      12 * β * Cut.contacts R r D := by
  let f (x y : Site) := axis a (flip a s σ) x * axis a (flip a s σ) y -
    axis a σ x * axis a σ y
  have hb (τ : Pattern N (box R)) (x y : Site) : |axis a τ x * axis a τ y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Cost.abs_axis a τ x)).trans
      (Cost.abs_axis a τ y)
  have hb' (x y) : |f x y| ≤ 2 :=
    (abs_sub ..).trans ((add_le_add (hb _ x y) (hb _ x y)).trans_eq one_add_one_eq_two)
  have hz (x) (hx : x ∈ box r) (y) (_ : y ∈ box R) (hy : ¬hit D y (Wire.wall R)) :
      f x y = 0 := by
    unfold f
    rw [fixed a σ (s := s) (x := x) (fun h => hi ⟨x,h⟩ hx),
      fixed a σ (s := s) (x := y) (fun h => hs ⟨y,h⟩ hy),sub_self]
  have hc := sum_le f hb' hz
  rw [crossing,crossing,← mul_sub,abs_mul,abs_of_nonneg hβ]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hc hβ).trans_eq (by ring))
  congr 2
  simp only [f,Finset.mul_sum,Finset.sum_sub_distrib]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Touch
