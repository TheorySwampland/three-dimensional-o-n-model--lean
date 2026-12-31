module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular.Oscillation
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular.Taylor
import Mathlib.Topology.Sequences

/-! Identification of the first magnetic derivative by the lattice
expansion. A further subsequence of slopes can be chosen separately
at each pair because the values have already converged everywhere. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular

open Filter Direction
open PhaseDiagram.Decay.Tensor (point corner)
open scoped Topology

variable {x z : Point} {r C : ℝ} {f : Point → ℝ}

private theorem of_quadratic {b : Fin 3 → ℝ}
    (h : ∀ᶠ y in 𝓝 x, |f y - f x - linear b (y-x)| ≤ C * dist y x ^ 2) :
    HasFDerivAt f (linear b) x := by
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)
  have ht : Tendsto (fun y => C * dist y x) (𝓝 x) (𝓝 0) := by
    simpa using ((show Tendsto (fun y => y) (𝓝 x) (𝓝 x) from tendsto_id).dist
      (tendsto_const_nhds (x := x))).const_mul C
  filter_upwards [h,ht.eventually_lt_const hε] with y hy hs
  rw [Real.norm_eq_abs,← dist_eq_norm]
  refine hy.trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs.le dist_nonneg

private theorem tendsto_linear {u : ℕ → Fin 3 → ℝ} {b : Fin 3 → ℝ}
    {y : ℕ → Point} (hu : Tendsto u atTop (𝓝 b)) (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun i => linear (u i) (y i)) atTop (𝓝 (linear b x)) := by
  simp_rw [linear_apply]
  exact tendsto_finsetSum _ fun d _ => (tendsto_pi_nhds.mp hu d).mul
    (((EuclideanSpace.proj d).continuous.tendsto x).comp hy)

variable {R : ℕ → ℕ} {M : ℕ → PairTable}

theorem PairPatch.reindex {u : ℕ → ℕ} (hp : PairPatch R M x z) (hu : Tendsto u atTop atTop) :
    PairPatch (R ∘ u) (M ∘ u) x z := by
  obtain ⟨r,C,hr,hC,he⟩ := hp
  exact ⟨r,C,hr,hC,hu.eventually he⟩

theorem PairPatch.differentiable (hp : PairPatch R M x z)
    (hR : Tendsto R atTop atTop) (hxz : x ≠ z)
    (hl : ∀ y, y ≠ z → Tendsto (fun i => readPair R M i (y,z)) atTop (𝓝 (f y))) :
    DifferentiableAt ℝ f x := by
  obtain ⟨r,C,hr,hC,he⟩ := hp
  let F := fun i u => M i u (corner (R i) z)
  let a := fun i => corner (R i) x
  let U := fun i => slope (R i) (F i) (a i)
  have hc : IsCompact {w : Fin 3 → ℝ | ∀ d, w d ∈ Set.Icc (-C) C} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have hu : ∀ᶠ i in atTop, ∀ d, U i d ∈ Set.Icc (-C) C := by
    filter_upwards [he,hR.eventually_ge_atTop 1,
      Metric.tendsto_nhds.mp (corner_limit hR x) _ hr,
      Metric.tendsto_nhds.mp (corner_limit hR z) _ hr] with i hi hn hx hz d
    have hd := (hi _ _ hx.le hz.le).first d
    apply abs_le.mp
    dsimp only [U,slope]
    rw [abs_mul,Nat.abs_cast]
    exact (le_div_iff₀' (Nat.cast_pos.mpr hn : (0:ℝ) < R i)).mp hd
  obtain ⟨b,_,v,hv,hb⟩ := hc.tendsto_subseq' (x := U) hu.frequently
  have ht := hv.tendsto_atTop
  refine (of_quadratic (b := b) (C := 18*C) ?_).differentiableAt
  filter_upwards [Metric.ball_mem_nhds x (show 0 < r/8 by positivity),
    (isOpen_ne_fun continuous_id continuous_const).mem_nhds hxz] with y hy hyz
  have hclose := Metric.mem_ball.mp hy
  have hδ := (corner_limit hR y).dist (corner_limit hR x)
  have hd := tendsto_linear hb (((corner_limit hR y).sub (corner_limit hR x)).comp ht)
  refine le_of_tendsto_of_tendsto ((((hl y hyz).sub (hl x hxz)).comp ht).sub hd).abs
    (((hδ.comp ht).pow 2).const_mul (18*C)) ?_
  suffices ∀ᶠ i in atTop, |readPair R M i (y,z) - readPair R M i (x,z) -
      linear (U i) (point (R i) (corner (R i) y) - point (R i) (a i))| ≤
      18*C*dist (point (R i) (corner (R i) y)) (point (R i) (a i))^2 from ht.eventually this
  filter_upwards [he,hR.eventually_ge_atTop 1,hδ.eventually_lt_const hclose,
    Metric.tendsto_nhds.mp (corner_limit hR x) _ (half_pos hr),
    Metric.tendsto_nhds.mp (corner_limit hR z) _ hr] with i hi hn hdist hx hz
  apply quadratic hn (F i) hC (show dist (point (R i) (corner (R i) y))
    (point (R i) (a i)) ≤ _ from le_rfl)
  intro w hw
  refine (hi w _ ?_ hz.le).mixed
  exact (dist_triangle _ (point (R i) (a i)) _).trans (by
    dsimp only [a] at *
    linarith only [hw,hx,hdist])

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular
