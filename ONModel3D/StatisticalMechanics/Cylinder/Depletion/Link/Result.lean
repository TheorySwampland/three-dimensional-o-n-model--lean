module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Link.Pair
import Mathlib.Tactic.Ring

/-! A free correlation in the finite chart carries a field mean from one
endpoint to the other. All amplitudes may vanish. In particular the bound
applies to the remaining amplitudes after a marked path is removed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Link

open Stiffness
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS (mean mean_nonneg)
open Displacement (links sign_bits bits_val)
open Sign (m m_sign interaction interaction_symm)

variable {I : Type} [AddCommGroup I] [Fintype I] [DecidableEq I]
    {β h : ℝ} {p : Site →+ I} {Λ : Finset Site} {a : I → ℝ}

omit [AddCommGroup I] in
theorem m_eq {A : I → I → ℝ} (hs : ∀ i j, A i j = A j i) (c a : I → ℝ) (i : I) :
    m A c a i = a i * mean (links A a) (c*a) i := by
  rw [m_sign hs,sign_bits]
  simp only [Color.word_single,bits_val,mean]

theorem result (hβ : 0 < β) (hh : 0 < h) (hp : Set.InjOn p (Λ : Set Site))
    (ha : a ∈ Set.Icc 0 1) (i : I) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    m (interaction β p) (fun _ => h) a (i+p y) * a (i+p x) * a (i+p y) *
      Stem.freeBox β Λ (read p i a) x y ≤ m (interaction β p) (fun _ => h) a (i+p x) := by
  let K := links (interaction β p) a
  let g := (fun _ : I => h) * a
  let U := Stem.freeBox β Λ (read p i a) x y
  have hg : 0 ≤ g := fun j => mul_nonneg hh.le (ha.1 j)
  have hK : ∀ x y, 0 ≤ K x y := links_nonneg hβ.le ha.1 p
  have hmn : 0 ≤ mean K g (i+p y) := mean_nonneg _ hK _ hg _
  have hu : 0 ≤ U := Stem.freeBox_nonneg hβ.le (fun _ => ha.1 _) _ _ _
  have hpair : mean K g (i+p y) * U ≤ mean K g (i+p x) :=
    (mul_le_mul_of_nonneg_left (free_le hβ.le hp ha.1 hg i hx hy) hmn).trans (carry hK hg _ _)
  have hsq : a (i+p y) * a (i+p y) ≤ 1 :=
    (mul_le_of_le_one_left (ha.1 _) (ha.2 _)).trans (ha.2 _)
  rw [m_eq (interaction_symm β p),m_eq (interaction_symm β p)]
  calc
    _ = a (i+p x) * (a (i+p y) * a (i+p y) * (mean K g (i+p y) * U)) := by
      unfold K g U
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (mul_nonneg hmn hu) hsq).trans hpair) (ha.1 _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Link
