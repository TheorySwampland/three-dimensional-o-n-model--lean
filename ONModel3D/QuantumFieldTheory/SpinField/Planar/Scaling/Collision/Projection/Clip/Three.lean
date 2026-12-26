module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Definition

/-! Only three allocations survive the degree cap. The two outer
binomial coefficients agree by symmetry. The middle one determines
the second coordinate of the right vector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open Filter
open Collision.Evolution (combine)
open scoped Topology

private noncomputable def entry (k : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) (l : ℕ) :=
  ((2*k+2).choose l : ℝ) * combine false 0 left (fun i j => F i j l (2*k+2-l))

private def three (k : ℕ) : Finset ℕ := {k,k+1,k+2}

variable {k : ℕ} {s : ℝ}

private theorem kept
    (hs : ((2*k+2).choose (k+1) : ℝ) = ((2*k+2).choose (k+2) : ℝ) * (s^2)⁻¹)
    (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ l ∈ three k, entry k F l) / 2^(2+(2*k+2)) =
      coefficient k * Coupled.product k left (right s) F := by
  have he : (2*k+2).choose k = (2*k+2).choose (k+2) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [three,Finset.sum_insert (by simp),Finset.sum_insert (by simp),Finset.sum_singleton]
  simp only [entry,show 2*k+2-k = k+2 by omega,show 2*k+2-(k+1) = k+1 by omega,
    show 2*k+2-(k+2) = k by omega,he,hs,coefficient,Coupled.product,combine,
    Evolution.weight,left,right,Bool.false_eq_true,↓reduceIte]
  ring

theorem clip_sum {ι : Type*} {L : Filter ι} {F : ι → ℕ → ℕ → ℕ → ℕ → ℝ}
    (hs : ((2*k+2).choose (k+1) : ℝ) = ((2*k+2).choose (k+2) : ℝ) * (s^2)⁻¹)
    (hf : ∀ i j l m, k+2 < l ∨ k+2 < m → Tendsto (fun a => F a i j l m) L (𝓝 0)) :
    Tendsto (fun a =>
      (∑ l ∈ Finset.range (2*k+2+1), ((2*k+2).choose l : ℝ) *
        combine false 0 left (fun i j => F a i j l (2*k+2-l))) / 2^(2+(2*k+2)) -
      coefficient k * Coupled.product k left (right s) (F a)) L (𝓝 0) := by
  have hsub : three k ⊆ Finset.range (2*k+2+1) := by
    intro l hl
    simp only [three,Finset.mem_insert,Finset.mem_singleton] at hl
    exact Finset.mem_range.mpr (by omega)
  have ht (l : ℕ) (hl : l ∈ Finset.range (2*k+2+1) \ three k) :
      Tendsto (fun a => entry k (F a) l) L (𝓝 0) := by
    have hn := (Finset.mem_sdiff.mp hl).2
    simp only [three,Finset.mem_insert,Finset.mem_singleton] at hn
    have hz : k+2 < l ∨ k+2 < 2*k+2-l := by omega
    have hm (i j : ℕ) := hf i j l _ hz
    simpa only [entry,combine,left,Evolution.weight,Bool.false_eq_true,↓reduceIte,
      one_mul,mul_one,zero_add,mul_zero] using
      (((hm 2 0).add (hm 0 2)).add ((hm 1 1).const_mul 2)).const_mul ((2*k+2).choose l : ℝ)
  have htail := (tendsto_finsetSum _ ht).div_const ((2:ℝ)^(2+(2*k+2)))
  rw [Finset.sum_const_zero,zero_div] at htail
  refine htail.congr fun a => ?_
  rw [Finset.sum_sdiff_eq_sub hsub,sub_div,kept hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
