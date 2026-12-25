module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Conditional
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Root
import Mathlib.Tactic

/-! The trace comparison before the thermodynamic limit, plateau/hit.md (3), with a
regularized direction. `c` can be chosen to express the prediction in magnetic units. -/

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

variable {δ c : ℝ} {n : ℕ}

/-- Squared length of a coordinate vector. -/
def radial (u : Fin n → ℝ) : ℝ := ∑ a, u a ^ 2

theorem radial_nonneg (u : Fin n → ℝ) : 0 ≤ radial u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_radial : Continuous (radial (n := n)) :=
  continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2

/-- The projection on the regularized direction plus the error at small length. -/
def direction (δ : ℝ) (M : Fin n → ℝ) (D : Fin n → Fin n → ℝ) : ℝ :=
  form D M / (radial M + δ) + δ / (radial M + δ) * size D

theorem continuous_direction (hδ : 0 < δ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → Fin n → ℝ) => direction δ p.1 p.2) := by
  have hp (p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)) : radial p.1 + δ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (radial_nonneg _) hδ).ne'
  unfold direction
  refine Continuous.add (Continuous.div₀ ?_ ((continuous_radial.comp continuous_fst).add
    continuous_const) hp) ((continuous_const.div₀
      ((continuous_radial.comp continuous_fst).add continuous_const) hp).mul ?_)
  · unfold form
    fun_prop
  · unfold size
    fun_prop

theorem continuous_bare : Continuous (bare (n := n)) := by
  unfold bare
  exact continuous_pi fun a => continuous_pi fun b => (by fun_prop)

theorem direction_continuous {X : Type} [TopologicalSpace X] {M : X → Fin n → ℝ}
    {D : X → Fin n → Fin n → ℝ} (hδ : 0 < δ) (hM : Continuous M) (hD : Continuous D) :
    Continuous fun x => direction δ (M x) (D x) :=
  (continuous_direction (n := n) hδ).comp (hM.prodMk hD)

theorem mean_direction (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (hx : x ∉ S)
    (hc : 0 < c) (hδ : 0 < δ) :
    (N.val - 1) * (1 - N.val * avoidKernel (N := N) J 0 S x x) ≤
      N.val * mean (spins J 0) fun σ : V → Spin N =>
        direction δ (fun a => c * magnet J S x σ a) (bare (second J S x σ)) := by
  have cH := Markov.continuous_spins (N := N) J 0
  have cK := Far.Domination.continuous_kernel (N := N) hJ0 S x x
  have cM : Continuous fun σ : V → Spin N => fun a => c * magnet J S x σ a :=
    continuous_pi fun a => continuous_const.mul (continuous_magnet a)
  have cG : Continuous fun σ : V → Spin N => second J S x σ :=
    continuous_pi fun a => continuous_pi fun b => continuous_second a b
  have cD : Continuous fun σ : V → Spin N =>
      direction δ (fun a => c * magnet J S x σ a) (bare (second J S x σ)) :=
    direction_continuous (n := N.val) hδ cM (continuous_bare.comp cG)
  have hm : mean (spins J 0) (fun σ : V → Spin N =>
      (N.val - 1) * (1 - N.val * kernel J S x x σ)) =
      (N.val - 1) * (1 - N.val * avoidKernel (N := N) J 0 S x x) := by
    rw [mean_const_mul, mean_sub _ continuous_const (continuous_const.fun_mul cK) cH,
      mean_const cH, mean_const_mul, mean_avoid hJ hJ0 hx]
  rw [← hm, ← mean_const_mul]
  refine mean_mono cH (continuous_const.fun_mul
    (continuous_const.fun_sub (continuous_const.fun_mul cK))) (continuous_const.fun_mul cD) fun σ => ?_
  refine direction_reg_le (M := fun a => c * magnet J S x σ a) N.pos (second_symm σ)
    (second_trace σ) hδ fun u hu => second_le hJ hJ0 hx σ u ?_
  apply mul_left_cancel₀ hc.ne'
  rw [mul_zero, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _).trans hu

/-- The finite graph estimate for the root bridge. -/
theorem weight_direction {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
    (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hc : 0 < c) (hδ : 0 < δ) (x : Site)
    (S : Finset Site) (k : ℕ) (hx : dyadicProjection k x ∉ S.image (dyadicProjection k)) :
    let p := dyadicProjection k
    let J := Far.Domination.link β p
    (N.val - 1) / 2 * weight h i j x S k ≤ mean (spins J 0) fun σ : DyadicTorus k → Spin N =>
      direction δ (fun a => c * magnet J (S.image p) (p x) σ a) (bare (second J (S.image p) (p x) σ)) := by
  have hn : 0 < (N.val : ℝ) := by exact_mod_cast N.pos
  have hn1 : 1 ≤ (N.val : ℝ) := by exact_mod_cast N.pos
  have hm := mean_direction (N := N) (J := Far.Domination.link β (dyadicProjection k))
    Far.Domination.link_symm (Far.Domination.link_nonneg h.pos.le)
    hx hc hδ
  refine (mul_le_mul_of_nonneg_left (weight_le h hij x S k hx)
    (div_nonneg (sub_nonneg.mpr hn1) zero_le_two)).trans ?_
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) hm) hn
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
