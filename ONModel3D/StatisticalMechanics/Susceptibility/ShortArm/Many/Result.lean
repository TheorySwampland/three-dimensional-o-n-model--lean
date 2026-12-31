module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Many.Product
import Mathlib.Tactic

/-! The cost of choosing the centres is paid before restoring the
prescribed signs. The remaining exterior mass is unchanged. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Many

open ExternalField
open ShortArm.Flag (Bond bonds axis draw)
open Cut (outer Factor mass)
open Pack (bad family trials)
open Score (record)

variable {N : ℕ+} {β h p : ℝ} {a j : Fin N} {n r : ℕ}
  {Λ : Finset Site} {w : Profile N} {ψ : Pattern N Λ → ℝ} {D : Finset Bond}

theorem bound (hβ : 0 ≤ β) (hf : Cut.Free β a j h) (hs : Small β a j h n p)
    (hp : 0 ≤ p) (hn : n ≤ r) (hi : box r ⊆ Λ)
    (hw : ∀ x, w x a = 0) (hinner : ∀ x ∈ box r, w x = axial j h x)
    (hψ : Factor a (box r) ψ) (hD : D ⊆ outer Λ (box r)) (k : ℕ) :
    let B := outer Λ (box r)
    mass β a Λ w B D (fun σ => ψ σ * draw β (bonds (box r)) (axis a σ) (bad n r k)) ≤
      ((box (r-n)).card : ℝ)^(k+1) * p^(k+1) * mass β a Λ w B D ψ := by
  classical
  let B := outer Λ (box r)
  let C := bonds (box r)
  let S := family n (r-n) (k+1)
  let m := mass β a Λ w B D ψ
  have hm : 0 ≤ m := Cut.mass_nonneg hβ hψ.pos
  have h₁ (A) : record B D A * bad n r k (A ∩ C) ≤
      ∑ X ∈ S, record B D A * trials n X A := by
    have h : bad n r k (A ∩ C) ≤ bad n r k A := by
      have hv : Cut.count r (r-n) (A ∩ C) ≤ Cut.count r (r-n) A := by
        rw [Cut.count_eq,Cut.count_eq]
        exact Nat.cast_le.mpr (Finset.card_le_card (fun _ hx =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
            Flag.hit_mono Finset.inter_subset_left (Finset.mem_filter.mp hx).2⟩))
      unfold bad
      split
      next hlt => rw [ite_eq_left (hlt.trans_le hv)]
      split <;> norm_num
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.trans (Pack.bad_le hn k A))
      (by unfold record; split <;> norm_num)
  have h₂ (X) (hX : X ∈ S) :
      score β a Λ w ψ (fun A => record B D A * trials n X A) ≤ p^(k+1)*m := by
    obtain ⟨⟨hx,hcard⟩,hd⟩ := Pack.mem_family.mp hX
    rw [← hcard]
    exact product hf hs hp hi hw hinner hψ hD (fun _ h => Pack.cube_subset (hx h) hn) hd
  dsimp only
  rw [← Score.localize hψ.cont (Score.outer_sub ..) (Flag.bonds_mono hi)
    (Score.disjoint ..) hD]
  refine (Score.mono hβ hψ.cont hψ.pos (fun A _ => h₁ A)).trans ?_
  rw [Score.sum hψ.cont S (fun X A => record B D A * trials n X A)]
  refine (Finset.sum_le_sum h₂).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Pack.family_card_le n (r-n) (k+1)) (by positivity)) hm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Many
