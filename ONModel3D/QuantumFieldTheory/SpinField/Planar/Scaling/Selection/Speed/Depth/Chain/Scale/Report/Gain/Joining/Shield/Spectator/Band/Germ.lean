module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Cauchy

/-! Taylor data at the common center with a rate independent of the pin, direction and region. Individual neighborhoods may shrink. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Filter Finset
open Acceleration.Start.Transfer
open scoped Classical Topology NNReal

variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → V} {g : ℝ → W} {h : ℝ → Y} {C : V →L[ℝ] W →L[ℝ] Y}
    {K L s : ℝ} {ρ : ℝ≥0}

structure Germ (K : ℝ) (f : ℝ → V) where
  one : 1 ≤ K
  z : ℕ → V
  bound : ∀ n, ‖z n‖ ≤ K^(n+1)
  sum : ∀ᶠ t in 𝓝 (0:ℝ), HasSum (fun n => t^n • z n) (f t)

namespace Germ

theorem absolute {z : ℕ → V} (hK : 1 ≤ K) (hb : ∀ n, ‖z n‖ ≤ K^(n+1)) :
    ∀ᶠ t in 𝓝 (0:ℝ), Summable fun n => ‖t^n • z n‖ := by
  have h : Tendsto (fun t : ℝ => ‖t‖ * K) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0:ℝ)).mul_const K
  have hp := zero_le_one.trans hK
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with t ht
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (mul_nonneg (norm_nonneg _) hp) ht).mul_right K)
  rw [norm_smul,norm_pow,mul_pow,mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_left (hb n) (by positivity)

def ofBound [CompleteSpace V] {z : ℕ → V}
    (hK : 1 ≤ K) (hb : ∀ n, ‖z n‖ ≤ K^(n+1)) :
    Germ K (fun t : ℝ => ∑' n, t^n • z n) :=
  ⟨hK,z,hb,(absolute hK hb).mono fun _ ht => ht.of_norm.hasSum⟩

def vector (hK : 1 ≤ K) (hρ : 0 < ρ) (e : VectorSeries.Series f K ρ 0) :
    Germ K f := by
  refine ⟨hK,e.z,e.bound,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < (ρ:ℝ) from hρ)] with t ht
  simpa only [zero_add] using e.sum t (by simpa only [Metric.mem_ball,dist_zero_right] using ht)

def linear (e : Germ K f) (A : V →L[ℝ] W) (hL : 1 ≤ L) (hA : ‖A‖ ≤ L) :
    Germ (L*K) (fun t => A (f t)) := by
  refine ⟨one_le_mul_of_one_le_of_one_le hL e.one,fun n => A (e.z n),fun n => ?_,?_⟩
  · rw [mul_pow]
    exact A.le_of_opNorm_le_of_le (hA.trans (le_self_pow₀ hL (Nat.succ_ne_zero _))) (e.bound n)
  filter_upwards [e.sum] with t ht
  simpa only [map_smul] using ht.mapL A

def add (e : Germ K f) {q : ℝ → V} (b : Germ L q) :
    Germ (K+L) (fun t => f t + q t) := by
  refine ⟨e.one.trans (le_add_of_nonneg_right (zero_le_one.trans b.one)),fun n => e.z n + b.z n,
    fun n => (norm_add_le ..).trans ((add_le_add (e.bound n) (b.bound n)).trans
      (pow_add_pow_le (zero_le_one.trans e.one) (zero_le_one.trans b.one) (Nat.succ_ne_zero _))),?_⟩
  filter_upwards [e.sum,b.sum] with t ht hu
  simpa only [smul_add] using ht.add hu

end Germ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
