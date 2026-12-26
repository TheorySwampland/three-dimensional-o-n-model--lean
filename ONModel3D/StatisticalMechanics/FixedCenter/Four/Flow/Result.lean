module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Regular
import Mathlib.Tactic

/-! The discrete forward/backward formula for the angular pressure. On
the observed path the smooth extensions disappear. The mean-square error
under the untilted Gaussian mesh is uniform in the bounded central data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream MeasureTheory Filter Finset

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (t : E → ℝ) (q : Base N V E) {b K : ℝ} {n : ℕ}

theorem eventually_error (hb : 0 < b) (hK : b*K ≤ 1/8) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ q, Bounded K q →
      Integrable (fun W => error G t q b n W ^ 2) (law (2*n) (Index E) (Ito.size b n)) ∧
      (∫ W, error G t q b n W ^ 2 ∂law (2*n) (Index E) (Ito.size b n)) ≤ ε := by
  filter_upwards [(compactFamily G t hb hK).eventually_error hb hε] with n hn q hq
  exact hn ⟨q,hq⟩

theorem change_eq (hb : 0 < b) (hK : b*K ≤ 1/8) (hn : 0 < n)
    (hq : Bounded K q) (W : Sample (2*n) (Index E)) (hw : ∀ i, Mesh.maximum W i ≤ 1/8)
    {j : Fin (2*n)} (hj : j ∈ Ito.later n) :
    let s := Ito.time b n j.val
    let s' := Ito.time b n (j.val+1)
    let x := X W j.val
    let x' := X W (j.val+1)
    Ito.change (cutPressure G t q) (cutField G t q) b n W j =
      pressure G t q s' x' - pressure G t q s x - Ito.size b n * rate G t q s x -
        (∑ i, forward G t q s x i * W j i) + ∑ i, backward G t q s' x' i * residual W j i := by
  have hs := (Ito.time_mem hb hn hj).1
  have hp := (half_pos hb).trans_le hs.1
  have hx : Small (X W j.val) := fun i => (abs_X_le W i j.isLt.le).trans (hw i)
  have hx' : Small (X W (j.val+1)) := fun i => (abs_X_le W i j.isLt).trans (hw i)
  have ht : Leaf.Pos (G.T q (Ito.time b n j.val) (X W j.val) true) :=
    fun i => lt_of_lt_of_le (by norm_num) (hq.radius G hb hK hs hx true i).1
  dsimp only [Ito.change]
  rw [cutPressure_eq G t q _ hx', cutPressure_eq G t q _ hx, cut_drift G t q _ hx,
    drift_eq G t q hp ht, cutField_eq G t q _ hx']
  simp only [cut_grad G t q _ hx, cutField_eq G t q _ hx, gradient_eq G t q hp ht]

theorem error_eq (hb : 0 < b) (hK : b*K ≤ 1/8) (hn : 0 < n)
    (hq : Bounded K q) (W : Sample (2*n) (Index E)) (hw : ∀ i, Mesh.maximum W i ≤ 1/8) :
    error G t q b n W =
      pressure G t q b (X W (2*n)) - pressure G t q (b/2) (X W n) -
      Ito.size b n * (∑ j ∈ Ito.later n, rate G t q (Ito.time b n j.val) (X W j.val)) -
      (∑ j ∈ Ito.later n, ∑ i, forward G t q (Ito.time b n j.val) (X W j.val) i * W j i) +
      (∑ j ∈ Ito.later n, ∑ i,
        backward G t q (Ito.time b n (j.val+1)) (X W (j.val+1)) i * residual W j i) := by
  rw [error, Ito.error, sum_congr rfl (fun _ hj => change_eq G t q hb hK hn hq W hw hj)]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    Ito.telescope (fun k => pressure G t q (Ito.time b n k) (X W k)) n,
    Ito.time_last b hn, Ito.time_first b hn, mul_sum]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
