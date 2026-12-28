module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction
public import MaximalCorrelation.Geometry

/-!
# Origin mirrors act by cubic signed permutations

The height of a lattice normal is additive. Its origin mirror therefore
acts by an integral matrix. A test vector of coordinate signs shows that
each row has absolute sum at most one. Surjectivity forces one nonzero
entry per row, and injectivity excludes an unused column.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

private theorem row_sign (f : Site →+ ℤ) (hu : ∀ x, ‖x‖ ≤ 1 → |f x| ≤ 1)
    (hs : Function.Surjective f) :
    ∃ (k : Fin 3) (b : Bool), ∀ x, f x = direction b * x k := by
  let a (i : Fin 3) := f (Pi.single i 1)
  have hf (x : Site) : f x = ∑ i, a i * x i := by
    have he : x = ∑ i, x i • (Pi.single i 1 : Site) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [he]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]
  let v : Site := fun i => if a i < 0 then -1 else 1
  have hv : ‖v‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    unfold v
    split <;> simp
  have ha : ∑ i, |a i| ≤ 1 := by
    have he : ∑ i, |a i| = f v := by
      rw [hf]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold v
      split
      · rw [abs_of_neg (by assumption), mul_neg_one]
      · rw [abs_of_nonneg (le_of_not_gt (by assumption)), mul_one]
    exact he.le.trans ((le_abs_self _).trans (hu _ hv))
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := hs 1
    simp [hf, h] at hx
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at ha
  have hp : 0 ≤ ∑ i ∈ Finset.univ.erase k, |a i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 := le_abs_self (a k)
  have h2 := neg_le_abs (a k)
  have hz : ∑ i ∈ Finset.univ.erase k, |a i| = 0 := by omega
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hz
  obtain ⟨b, hb⟩ : ∃ b, a k = direction b := by
    by_cases h : 0 < a k
    · exact ⟨true, show a k = 1 by omega⟩
    · exact ⟨false, show a k = -1 by omega⟩
  refine ⟨k, b, fun x => ?_⟩
  rw [hf, Finset.sum_eq_single k, hb]
  · intro i hi hne
    rw [abs_eq_zero.mp (hh i (Finset.mem_erase.mpr ⟨hne, hi⟩)), zero_mul]
  · simp

theorem mirror_signedPermutation (n : Normal) :
    ∃ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
      n.mirror 0 = signedPermutation π (direction ∘ s) := by
  let f (i : Fin 3) : Site →+ ℤ := {
    toFun x := n.mirror 0 x i
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [n.mirror_zero, map_add, add_smul, Pi.sub_apply, Pi.add_apply]
      abel }
  have hu (i : Fin 3) (x : Site) (hx : ‖x‖ ≤ 1) : |f i x| ≤ 1 := by
    have hn : ‖n.mirror 0 x‖ ≤ 1 := by
      have hd := (n.mirror_isometry 0).dist_eq x 0
      rw [show n.mirror 0 0 = 0 by simp, dist_zero_right, dist_zero_right] at hd
      exact hd.le.trans hx
    have hh := (norm_le_pi_norm (n.mirror 0 x) i).trans hn
    rw [Int.norm_eq_abs] at hh
    change |n.mirror 0 x i| ≤ 1
    exact_mod_cast hh
  have hs (i : Fin 3) : Function.Surjective (f i) := by
    intro z
    refine ⟨n.mirror 0 (Pi.single i z), ?_⟩
    change n.mirror 0 (n.mirror 0 _) i = z
    rw [n.mirror_mirror, Pi.single_eq_same]
  choose p s h using fun i => row_sign (f i) (hu i) (hs i)
  have hp : Function.Surjective p := by
    intro j
    by_contra! hj
    have he : n.mirror 0 (Pi.single j 1) = n.mirror 0 0 := by
      funext i
      change f i (Pi.single j 1) = f i 0
      rw [h, Pi.single_eq_of_ne (hj i), mul_zero, map_zero]
    have hz := congrFun ((n.mirror_involutive 0).injective he) j
    simp at hz
  let π : Equiv.Perm (Fin 3) := Equiv.ofBijective p
    ⟨Finite.injective_iff_surjective.mpr hp, hp⟩
  exact ⟨π, s, funext fun x => funext fun i => h i x⟩

theorem prediction_mirror (X : Observable) (r : ℕ) (n : Normal) :
    prediction (fun σ => X (σ ∘ n.mirror 0)) r = prediction X r := by
  obtain ⟨π, s, h⟩ := mirror_signedPermutation n
  rw [h, prediction_signedPermutation]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
