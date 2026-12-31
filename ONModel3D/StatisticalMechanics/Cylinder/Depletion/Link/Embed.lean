module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Volume
import IsingI.Barrier.GKS
import Mathlib.Tactic.Ring

/-! Embed a directed free Ising table into a larger ferromagnetic system.
Averaging the two directions first allows comparison with a table that
puts half a bond on each orientation. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Link

open Stiffness
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V W : Type} [Fintype V] [Fintype W] {J : V → V → ℝ} {K : W → W → ℝ}
    {g : W → ℝ} {f : V → W}

private theorem symmetric_pair (J : V → V → ℝ) (x y : V) :
    correlation (fun i j => (J i j + J j i) / 2) 0 x y = correlation J 0 x y := by
  have hm (s : V → Bool) :
      mass (fun i j => (J i j + J j i) / 2) 0 s = mass J 0 s := by
    have hp (i j : V) :
        (J i j + J j i) / 2 * sgn (s i) * sgn (s j) =
          (J i j * sgn (s i) * sgn (s j) + J j i * sgn (s j) * sgn (s i)) / 2 := by
      ring
    have ht : (∑ i, ∑ j, J j i * sgn (s j) * sgn (s i)) =
        ∑ i, ∑ j, J i j * sgn (s i) * sgn (s j) := Finset.sum_comm
    unfold mass
    congr 1
    simp only [hamiltonian,hp,← Finset.sum_div,Finset.sum_add_distrib,ht]
    ring
  simp only [correlation,average,part,hm]

theorem correlation_embed (hf : Function.Injective f) (hJ : ∀ i j, 0 ≤ J i j)
    (hK : ∀ i j, 0 ≤ K i j) (hg : 0 ≤ g)
    (hle : ∀ i j, J i j + J j i ≤ 2 * K (f i) (f j)) (x y : V) :
    correlation J 0 x y ≤ correlation K g (f x) (f y) := by
  classical
  let : Nonempty V := ⟨x⟩
  let B (i j : V) := (J i j + J j i) / 2
  let u := Function.invFun f
  have hu : Function.LeftInverse u f := Function.leftInverse_invFun hf
  let A (i j : W) := if i ∈ Set.range f ∧ j ∈ Set.range f then B (u i) (u j) else 0
  have hin (i j : V) : A (f i) (f j) = B i j := by
    unfold A
    rw [ite_eq_left ⟨Set.mem_range_self _,Set.mem_range_self _⟩,hu i,hu j]
  have hab (i j : W) : |A i j| ≤ K i j := by
    by_cases h : i ∈ Set.range f ∧ j ∈ Set.range f
    · obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := h
      rw [hin,abs_of_nonneg (show 0 ≤ B i j from
        div_nonneg (add_nonneg (hJ i j) (hJ j i)) zero_le_two)]
      exact (div_le_iff₀ zero_lt_two).mpr ((hle i j).trans_eq (mul_comm ..))
    unfold A
    rw [ite_eq_right h,abs_zero]
    exact hK i j
  rw [← symmetric_pair,← Stem.correlation_comp (J := B) (K := A) hf hin
    (fun _ hi _ => ite_eq_right fun h => hi h.1) (fun _ hj _ => ite_eq_right fun h => hj h.2)]
  exact (le_abs_self _).trans (IsingI.Barrier.abs_correlation_le hab
    (fun i => by simpa only [Pi.zero_apply,abs_zero] using hg i) _ _)

theorem carry (hK : ∀ i j, 0 ≤ K i j) (hg : 0 ≤ g) (x y : W) :
    mean K g y * correlation K g x y ≤ mean K g x := by
  have h := Local.cov_one_two_nonneg hK hg y x y
  have he : (fun s : W → Bool => sgn (s y) * (sgn (s x) * sgn (s y))) =
      fun s => sgn (s x) := by
    funext s
    rw [mul_left_comm,sgn_sq,mul_one]
  rw [Local.cov,he,sub_nonneg] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Link
