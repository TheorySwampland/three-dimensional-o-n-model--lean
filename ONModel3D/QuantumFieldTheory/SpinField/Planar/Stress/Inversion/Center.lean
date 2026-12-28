module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Weighted

/-! Normalize the exterior by a single translation and positive
dilation. The filter is changed only by a positive constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (Word frame frame_time frame_twice distinct_pair Permutes)
open Insertion.Radial (axisTime)
open Shear (diameter Direction shellPair)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ h : ℝ}
    {k n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n}


open StressTensor.Primary (move move_injective)

variable {x : Point 2}

theorem exterior_scale (hx : Function.Injective (Fin.cons x y)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, 1 < radius (move 1 (-(r • x)) r (y i)) := by
  have hp (i : Fin n) : 0 < radius (y i - x) :=
    radius_pos (sub_ne_zero.mpr (fun e => (Fin.cons_injective_iff.mp hx).1 ⟨i, e⟩))
  have ht : ∀ᶠ r : ℝ in atTop, ∀ i, (radius (y i - x))⁻¹ < r :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨r, hr, hr'⟩ := ((eventually_gt_atTop 0).and ht).exists
  refine ⟨r, hr, fun i => ?_⟩
  rw [move, one_mulVec, ← sub_eq_add_neg, ← smul_sub, radius_smul hr.le]
  exact (inv_lt_iff_one_lt_mul₀ (hp i)).mp (hr' i)

variable {ι : Type} [Fintype ι]

theorem signed_limit
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (he : Permutes G) (hr : G.IsReflectionPositive)
    (hf : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Frames G l)
    (ht : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Translates G l)
    (hi : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l)
    (hS : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Similar G Δ l)
    (hl : count l = k) (hx : Function.Injective (Fin.cons x y))
    (u : ι → Direction) (c : ι → ℝ)
    (hn : Tendsto (fun h => shellNorm K u c h / h ^ 6) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => signedRead (pair G Δ l y) x u c h / (2 * h) ^ 3) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r, hr', ho⟩ := exterior_scale hx
  let b := -(r • x)
  have m0 : move 1 b r x = 0 := by simp [move, b]
  have hQ : (1 : Tensor).transpose * 1 = 1 := by simp
  have hd := (move_injective hQ b hr').comp (Fin.cons_injective_iff.mp hx).2
  have hz := signed_limit_zero hm hc he hr hf ht hi ((count_transform 1 l).trans hl) hd ho u c hn
  have hlim := (hz.comp (UniqueCFT.tendsto_pos_mul_zero hr')).const_mul (r ^ 3 / scaling Δ l r)
  rw [mul_zero] at hlim
  have hpair (i : Fin 2) := hS _ _ ((count_pair l i).trans hl)
  have hne : scaling Δ l r ≠ 0 := (Real.rpow_pos_of_pos hr' _).ne'
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_all.mpr
    (fun j : ι => eventually_pair hx (u j).property)] with h hh hg
  change 0 < h at hh
  have hev : signedRead (pair G Δ (transform 1 ∘ l) (move 1 b r ∘ y)) 0 u c (r * h) =
      scaling Δ l r * signedRead (pair G Δ l y) x u c h := by
    rw [signedRead, signedRead, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsim := similar_pair hpair hh hQ b hr' (hg j)
    rw [m0, one_mulVec] at hsim
    rw [hsim, mul_left_comm]
  simp only [Function.comp_apply]
  rw [hev]
  field_simp

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
