module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Plane
import Mathlib.Tactic

/-! The selected-plane version of the finite graph comparison from plateau/hit.md (3).
The cost of replacing a direction in this plane involves only its complex double label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Stiffness Stiffness.Predict LayerBridge.Capacity
open LeeYang (mean)
open Markov (spins off rest vectors)
open Far.Domination (pole kernel)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ}
  {S : Finset V} {x : V}

variable {i j : Fin N} {δ c : ℝ}

/-- Each diagonal second moment has the same mean. -/
theorem mean_diagonal (hJ : ∀ x y, J x y = J y x) (S : Finset V) (x : V) (a : Fin N) :
    mean (spins J 0) (fun σ => second J S x σ a a) = (N.val : ℝ)⁻¹ := by
  have hd (k : Fin N) : mean (spins J 0) (fun σ => second J S x σ k k) =
      openKernel (N := N) J 0 x x := by
    have hc := continuous_coord (pole k) (V := V) x
    have h1 := mean_mul_given (J := J) (h := 0) (S := S) (G := fun _ => 1) continuous_const
      (fun _ _ _ => rfl) (hc.fun_mul hc)
    simp only [one_mul] at h1
    exact h1.trans (mean_coord_mul hJ (by simp [Far.Domination.pole]) (fun _ => inner_zero_right _) x x)
  have hc := mean_sum (J := J) (h := 0) (F := fun k σ => second J S x σ k k)
    Finset.univ (fun k : Fin N => continuous_second k k)
  simp only [second_trace, hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  rw [mean_const (Markov.continuous_spins _ _)] at hc
  rw [hd]
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hc.symm)

theorem mean_plane (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (hx : x ∉ S)
    (hij : i ≠ j) (hc : 0 < c) (hδ : 0 < δ) :
    2 / (N.val : ℝ) - 2 * avoidKernel (N := N) J 0 S x x ≤
      mean (spins J 0) fun σ : V → Spin N =>
        planar δ (c * spin i j (magnet J S x σ)) (tensor i j (second J S x σ)) := by
  have cH := Markov.continuous_spins (N := N) J 0
  have cK := Far.Domination.continuous_kernel (N := N) hJ0 S x x
  have cM : Continuous fun σ : V → Spin N => magnet J S x σ :=
    continuous_pi fun a => continuous_magnet a
  have cG : Continuous fun σ : V → Spin N => second J S x σ :=
    continuous_pi fun a => continuous_pi fun b => continuous_second a b
  have cD : Continuous fun σ : V → Spin N =>
      planar δ (c * spin i j (magnet J S x σ)) (tensor i j (second J S x σ)) :=
    planar_continuous hδ (continuous_const.mul ((continuous_spin i j).comp cM))
      ((continuous_tensor i j).comp cG)
  have c2 := (continuous_second (J := J) (S := S) (x := x) i i).fun_add
    (continuous_second (J := J) (S := S) (x := x) j j)
  have hm : mean (spins J 0) (fun σ : V → Spin N =>
      second J S x σ i i + second J S x σ j j - 2 * kernel J S x x σ) =
      2 / (N.val : ℝ) - 2 * avoidKernel (N := N) J 0 S x x := by
    rw [mean_sub _ c2 (continuous_const.fun_mul cK) cH,
      mean_add _ (continuous_second (J := J) (S := S) (x := x) i i)
        (continuous_second (J := J) (S := S) (x := x) j j) cH, mean_const_mul,
      mean_avoid hJ hJ0 hx, mean_diagonal hJ, mean_diagonal hJ, div_eq_mul_inv, two_mul (N.val : ℝ)⁻¹]
  rw [← hm]
  refine mean_mono cH (c2.fun_sub (continuous_const.fun_mul cK)) cD fun σ => ?_
  have he : (c:ℂ) * spin i j (magnet J S x σ) = spin i j (fun a => c * magnet J S x σ a) := by
    simp only [spin, Complex.ofReal_mul]
    ring
  rw [he]
  refine plane_le hij (second_symm σ j i) hδ fun u hu => second_le hJ hJ0 hx σ u ?_
  apply mul_left_cancel₀ hc.ne'
  rw [mul_zero, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _).trans hu


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
