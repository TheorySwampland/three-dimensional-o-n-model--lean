module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Axis
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Moment

/-! Cubic symmetry bounds radial sums by three sums in a single fixed
coordinate. The weight need not be monotone, so this applies also to
bands of displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open PhaseDiagram
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (fieldKernel)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)

variable {N : ℕ+} {β h : ℝ} {i j : Fin N}
  (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)

include hN hij hβ hh

theorem neg (x : Site) : fieldKernel β i j h (-x) = fieldKernel β i j h x :=
  (reading hN hij hβ hh).neg x

theorem cubic (π : Equiv.Perm (Fin 3)) (x : Site) :
    fieldKernel β i j h (x ∘ π) = fieldKernel β i j h x := by
  have he : signedPermutation π 1 x = x ∘ π := by
    funext k
    simp [signedPermutation]
  rw [← he]
  exact (reading hN hij hβ hh).cubic π 1 (fun _ => .inl rfl) x

theorem radial_le {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hs : Summable fun x : Site => w (x 0).natAbs * fieldKernel β i j h x) :
    (∑' x, w (rad x) * fieldKernel β i j h x) ≤
      3 * ∑' x : Site, w (x 0).natAbs * fieldKernel β i j h x := by
  let f (k : Fin 3) (x : Site) := w (x k).natAbs * fieldKernel β i j h x
  let e (k : Fin 3) : Site ≃ Site :=
    ⟨fun x => x ∘ Equiv.swap 0 k, fun x => x ∘ Equiv.swap 0 k,
      fun x => funext fun i => by simp, fun x => funext fun i => by simp⟩
  have he (k : Fin 3) (x : Site) : f 0 (e k x) = f k x := by
    change w (x (Equiv.swap 0 k 0)).natAbs * fieldKernel β i j h (x ∘ Equiv.swap 0 k) = _
    rw [Equiv.swap_apply_left, cubic hN hij hβ hh]
  have hs' (k : Fin 3) : Summable (f k) :=
    (hs.comp_injective (e k).injective).congr (he k)
  have h0 (k : Fin 3) : (∑' x, f k x) = ∑' x, f 0 x :=
    (tsum_congr (fun x => (he k x).symm)).trans ((e k).tsum_eq _)
  have hp (x : Site) (r : ℕ) :=
    mul_nonneg (hw r) (nonneg hN hij hβ hh x)
  have h1 (x : Site) : w (rad x) * fieldKernel β i j h x ≤ ∑ k, f k x := by
    obtain ⟨k,hk⟩ := Decay.Radial.exists_rad x
    rw [← hk]
    exact Finset.single_le_sum (f := fun m => f m x) (fun _ _ => hp x _) (Finset.mem_univ k)
  have h2 : Summable fun x => ∑ k, f k x := summable_sum fun k _ => hs' k
  refine le_trans ((Summable.of_nonneg_of_le (fun x => hp x (rad x)) h1 h2).tsum_le_tsum
    h1 h2) (le_of_eq ?_)
  rw [Summable.tsum_finsetSum fun k _ => hs' k]
  simp only [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num [f]

theorem moment_le :
    (∑' x, (rad x : ℝ) ^ 2 * fieldKernel β i j h x) ≤
      3 * ∑' x : Site, (x 0 : ℝ) ^ 2 * fieldKernel β i j h x := by
  have hs : Summable fun x : Site => ((x 0).natAbs : ℝ) ^ 2 * fieldKernel β i j h x := by
    simpa only [Nat.cast_natAbs, Int.cast_abs, sq_abs] using
      (Stiffness.Slab.fieldKernel_moment hN hij hβ hh).2
  simpa only [Nat.cast_natAbs, Int.cast_abs, sq_abs] using
    radial_le hN hij hβ hh (w := fun r => (r : ℝ) ^ 2) (fun _ => sq_nonneg _) hs

theorem radial_set_le (p : ℕ → Prop) [DecidablePred p] :
    (∑' x, if p (rad x) then fieldKernel β i j h x else 0) ≤
      3 * ∑' x : Site, if p (x 0).natAbs then fieldKernel β i j h x else 0 := by
  let w (r : ℕ) := if p r then (1 : ℝ) else 0
  have hw (r) : 0 ≤ w r := ite_nonneg zero_le_one le_rfl
  have hs : Summable fun x : Site => w (x 0).natAbs * fieldKernel β i j h x :=
    Summable.of_nonneg_of_le
      (fun x => mul_nonneg (hw _) (nonneg hN hij hβ hh x))
      (fun x => mul_le_of_le_one_left (nonneg hN hij hβ hh x) (by unfold w; split_ifs <;> simp))
      (summable hN hij hβ hh)
  simpa only [w, ite_mul, one_mul, zero_mul] using radial_le hN hij hβ hh hw hs

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
