module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Definition
public import NonzeroQFT.RegularityMoment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Oscillation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! The sampled kernel is continuous away from collisions by mesh
oscillation. Euclidean covariance of the reconstructed moments then
identifies it with its axial restriction, without a dilation law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (productTest productTest_apply moment_product radius_tendsto)
open NonGaussian.Harmonic
open Collision.Split (bump bump_at)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationPointEquiv rotationRealTestCLM rotationRealTestCLM_apply IsUnitBumpAt
    shiftProbe shiftProbe_apply)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ} {a : ℕ → Spacing} {μ : FieldLaw 2} {K : Shape}
  {x y : Point 2} {Q : Matrix (Fin 3) (Fin 3) ℝ}

theorem Sampled.continuousAt (hk : Sampled ν z a K) (h : Regular ν z Δ)
    (hv : Vanishing a) (hxy : x ≠ y) :
    ContinuousAt (fun u : Point 2 × Point 2 => K u.1 u.2) (x,y) := by
  have ha := NonGaussian.Ratio.tendsto_atBot_of_vanishing hv
  have hne : ∀ᶠ u : Point 2 × Point 2 in 𝓝 (x,y), 0 < dist u.1 u.2 :=
    (continuous_fst.dist continuous_snd).continuousAt.eventually (lt_mem_nhds (dist_pos.mpr hxy))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,ho⟩ := h.oscillation x y hxy (half_pos hε)
  filter_upwards [hne, Metric.ball_mem_nhds (x,y) (half_pos hδ)] with u hu hd
  have hd' := Metric.mem_ball.mp hd
  rw [Prod.dist_eq, max_lt_iff] at hd'
  have ht := ((hk _ _ (dist_pos.mp hu)).sub (hk _ _ hxy)).abs
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto ht ?_) (half_lt_self hε)
  filter_upwards [ha.eventually ho, hv.eventually_le_const (half_pos hδ)] with j hj hsmall
  have hn {p q : Point 2} (hp : dist p q < δ/2) : dist (rounded (a j) p) q ≤ δ :=
    (dist_triangle _ p _).trans
      ((add_le_add ((rounded_dist _ _).trans hsmall) hp.le).trans_eq (add_halves _))
  exact hj _ _ _ _ (hn hd'.1) (hn hd'.2)
    ((rounded_dist _ _).trans (hsmall.trans (half_le_self hδ.le)))
    ((rounded_dist _ _).trans (hsmall.trans (half_le_self hδ.le)))

theorem pair_motion
    (hr : ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Reconstructs μ M W)
    (hQ : Q.transpose * Q = 1) (y : Point 2) (f g : RealTest) :
    pair μ (shiftProbe y (rotationRealTestCLM Q hQ f))
      (shiftProbe y (rotationRealTestCLM Q hQ g)) = pair μ f g := by
  obtain ⟨M, W, hm, hos, _⟩ := hr
  have he := hos.euclidean 2 (fun _ => 0) Q (-Q.mulVec y) hQ
    (productTest ![f, g]) (productTest ![shiftProbe y (rotationRealTestCLM Q hQ f),
      shiftProbe y (rotationRealTestCLM Q hQ g)]) (by
        intro X
        simp only [productTest_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          shiftProbe_apply, rotationRealTestCLM_apply, Matrix.mulVec_sub, ← sub_eq_add_neg])
  rw [moment_product hm, moment_product hm] at he
  simp only [mixedMoment, Fin.prod_univ_two] at he
  exact congrArg (2 * ·) (Complex.ofReal_injective he)

theorem motion
    (hr : ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Reconstructs μ M W)
    (hp : PairLimit μ K) (hxy : x ≠ y) (hQ : Q.transpose * Q = 1) :
    K x y = K (Q.mulVec (x - y)) 0 := by
  let T := rotationPointEquiv Q hQ
  have hn : Q.mulVec (x - y) ≠ 0 :=
    (map_ne_zero_iff T T.injective).mpr (sub_ne_zero.mpr hxy)
  let move (f : RealTest) := shiftProbe y (rotationRealTestCLM Q hQ f)
  let C := ‖T.symm.toContinuousLinearMap‖
  have hs : Tendsto (fun j => C * Rotation.radius j) atTop (𝓝 0) := by
    simpa only [mul_zero] using radius_tendsto.const_mul C
  have hf (w : Point 2) (j : ℕ) :
      IsUnitBumpAt (move (bump (Q.mulVec (w - y)) j)) w (C * Rotation.radius j) := by
    simpa only [sub_add_cancel] using (Magnetic.rotated hQ (bump_at (Q.mulVec (w - y)) j)).shift y
  have hg (j) : IsUnitBumpAt (move (bump 0 j)) y (C * Rotation.radius j) := by
    simpa only [sub_self, Matrix.mulVec_zero] using hf y j
  refine tendsto_nhds_unique_of_eventuallyEq (hp _ _ hxy _ _ _ hs (hf x) hg)
    (hp _ _ hn _ _ _ radius_tendsto (bump_at _) (bump_at _)) ?_
  exact Eventually.of_forall fun _ => pair_motion hr hQ y _ _

theorem radial (h : Regular ν z Δ) (hv : Vanishing a) (hk : Sampled ν z a K)
    (hp : PairLimit μ K)
    (hr : ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Reconstructs μ M W) :
    Radial K := by
  refine ⟨fun t => K (Pair.axisPoint t) 0, ?_, ?_⟩
  · have hc : Continuous Pair.axisPoint := by
      refine continuous_pi fun i => ?_
      by_cases hi : i = 0
      · simp [Pair.axisPoint, hi, continuous_id']
      · simp [Pair.axisPoint, hi, continuous_const]
    intro t ht
    exact ((hk.continuousAt h hv (Pair.axis_ne ht)).comp (f := fun t => (Pair.axisPoint t, 0))
      (hc.prodMk (continuous_const (y := (0:Point 2)))).continuousAt).continuousWithinAt
  · intro x y hxy
    obtain ⟨Q,hQ,he⟩ := Magnetic.axis (x-y)
    rw [motion hr hp hxy hQ, he, radius_eq_length]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
