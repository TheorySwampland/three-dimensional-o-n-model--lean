module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Window.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window

/-! Rounded profiles converge to the chosen windows inside one bounded region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open QFTInfra.Foundation
open Stress (position)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity)
open Selection.Network.Eliminate.Origin.Cap.Traction (Room Steady roots side current blur profile_far blur_far)
open Response.Probe (profile)
open Collision (rounded rounded_dist)
open Read (Apart)

variable {m : ℕ} {f : Fin m → RealTest} {v : Fin m → Point 2} {P : Potential}
    {r D h : ℝ} {a : Spacing} {y : Config 2 m} {x : Point 2}

open Stress.Shear.Net.Law.Limit (Motion)
open Selection.Network.Eliminate.Origin.Cap.Traction (profile_motion)

theorem motion_uniform {g : ℕ → RealTest} {F : RealTest} (hg : Motion g F)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x, |g n x - F x| ≤ ε := by
  obtain ⟨p,hp,hs⟩ := hg.uniform
  obtain ⟨C,hC⟩ := hp.1.exists_bound_of_continuous p.continuous
  have hc : 0 < |C| + 1 := by positivity
  filter_upwards [hs (ε / (|C| + 1)) (by positivity)] with n hn x
  refine (hn x).trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
    (div_mul_cancel₀ _ hc.ne'))
  exact (le_abs_self _).trans ((hC x).trans
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))

theorem motion_bound {g : ℕ → RealTest} {F : RealTest} (hg : Motion g F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x, |g n x| ≤ C := by
  obtain ⟨C,hC⟩ := hg.compact.exists_bound_of_continuous F.continuous
  refine ⟨1 + |C|,by positivity,?_⟩
  filter_upwards [motion_uniform hg zero_lt_one] with n hn x
  exact (norm_le_norm_sub_add (g n x) (F x)).trans (add_le_add (hn x) ((hC x).trans (le_abs_self _)))

theorem motion_point {g : ℕ → RealTest} {F : RealTest} (hg : Motion g F)
    {u : ℕ → Point 2} (hu : Tendsto u atTop (𝓝 x)) : Tendsto (fun n => g n (u n)) atTop (𝓝 (F x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [motion_uniform hg (half_pos hε),
    Metric.tendsto_nhds.mp ((F.continuous.tendsto x).comp hu) _ (half_pos hε)] with i hi hj
  rw [Real.dist_eq] at hj ⊢
  exact (abs_sub_le _ (F (u i)) _).trans_lt ((add_lt_add_of_le_of_lt (hi _) hj).trans_eq (add_halves _))

variable {a : ℕ → Spacing} {h : ℕ → ℝ}

theorem window_limit (hf : ∀ i, HasCompactSupport ⇑(f i))
    (ha : Vanishing a) (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) (y : Config 2 m) :
    Tendsto (fun j => Integral.tests (a j) (windows (a j) (h j) hf) y)
      atTop (𝓝 (∏ i, f i (y i))) := by
  refine tendsto_finsetProd _ fun i _ => motion_point
    (profile_motion (hf i) hp ht ha) ?_
  exact (Collision.tendsto_rounded (y i)).comp (NonGaussian.Ratio.tendsto_atBot_of_vanishing ha)

theorem window_size (hf : ∀ i, HasCompactSupport ⇑(f i))
    (ha : Vanishing a) (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ y : Config 2 m,
      |Integral.tests (a j) (windows (a j) (h j) hf) y| ≤ C := by
  choose C hC hu using fun i => motion_bound (profile_motion (hf i) hp ht ha)
  refine ⟨∏ i, C i,Finset.prod_nonneg (fun i _ => hC i),?_⟩
  filter_upwards [eventually_all.mpr hu] with j hj y
  rw [Integral.tests,Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hj i _)

theorem window_support (hr : Room f v P r D) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (ha : Vanishing a) (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ y : Config 2 m, Integral.tests (a j) (windows (a j) (h j) hf) y ≠ 0 →
      y ∈ Metric.closedBall 0 (D+2) := by
  have hs := (ht.const_mul 7).add (show Tendsto (fun j => (a j).val) atTop (𝓝 0) from ha)
  rw [mul_zero,add_zero] at hs
  have hD := hr.size
  filter_upwards [hs.eventually_le_const one_pos,Tendsto.eventually_le_const zero_lt_one ha]
    with j hj hj' y hy
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hi := rounded_dist (a j) (y i)
  rw [dist_comm,dist_eq_norm] at hi
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add (hi.trans hj') (windows_bound hr hf (hp j) hj hy i)).trans_eq (by ring))

theorem window_vanish (hf : ∀ i, HasCompactSupport ⇑(f i))
    (ha : Vanishing a) (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    {i : Fin m} (hy : y i ∉ tsupport ⇑(f i)) :
    ∀ᶠ j in atTop, Integral.tests (a j) (windows (a j) (h j) hf) y = 0 := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport _).isOpen_compl.mem_nhds hy)
  have ha' : Tendsto (fun j => (a j).val) atTop (𝓝 0) := ha
  have hs := ((ht.const_mul 7).add ha').add ha'
  rw [mul_zero,add_zero,add_zero] at hs
  filter_upwards [hs.eventually_lt_const hδ] with j hj
  by_contra hn
  obtain ⟨p,hs,he⟩ := close_windows hf (hp j) hn i
  refine hd (show p ∈ Metric.ball (y i) δ from ?_) hs
  rw [Metric.mem_ball]
  rw [← dist_eq_norm,dist_comm] at he
  exact (dist_triangle _ _ _).trans_lt ((add_le_add he (rounded_dist _ _)).trans_lt hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
