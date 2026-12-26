module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Passing through the two-copy mean. Uniform convergence suffices
for arbitrary filter limits. For series a summable bound away from
finitely many exceptional terms is enough. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open Filter NonGaussian.Bridge
open scoped Topology

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

theorem abs_mean_le {F : Sample I → ℝ} {c : ℝ} (hF : Continuous F) (h : ∀ s, |F s| ≤ c) :
    |mean g F| ≤ c := by
  rw [abs_le]
  exact ⟨(mean_const g (-c)).symm.le.trans
    (mean_mono g continuous_const hF fun s => (abs_le.mp (h s)).1),
    (mean_mono g hF continuous_const fun s => (abs_le.mp (h s)).2).trans_eq (mean_const g c)⟩

theorem tendsto_mean {J : Type*} {L : Filter J} [L.NeBot]
    {F : J → Sample I → ℝ} {f : Sample I → ℝ}
    (hF : ∀ᶠ j in L, Continuous (F j)) (ht : TendstoUniformly F f L) :
    Tendsto (fun j => mean g (F j)) L (𝓝 (mean g f)) := by
  have hf := ht.continuous hF.frequently
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hF,Metric.tendstoUniformly_iff.mp ht (ε/2) (half_pos hε)] with j hj hu
  rw [dist_comm,Real.dist_eq,← mean_sub g hf hj]
  exact (abs_mean_le g (hf.sub hj) fun s => by simpa [Real.dist_eq] using (hu s).le).trans_lt
    (half_lt_self hε)

theorem hasSum_mean_of_eventually {J : Type} {F : J → Sample I → ℝ} {u : J → ℝ}
    (hF : ∀ j, Continuous (F j)) (hu : Summable u)
    (hb : ∀ᶠ j in cofinite, ∀ s, ‖F j s‖ ≤ u j) :
    HasSum (fun j => mean g (F j)) (mean g fun s => ∑' j, F j s) := by
  have ht := tendstoUniformly_tsum_of_cofinite_eventually hu hb
  have hc (t : Finset J) : Continuous (fun s => ∑ j ∈ t, F j s) :=
    continuous_finsetSum t fun j _ => hF j
  exact (tendsto_mean g (Eventually.of_forall hc) ht).congr fun t =>
    mean_finsetSum g t F (fun j _ => hF j)

theorem hasSum_mean {J : Type} {F : J → Sample I → ℝ} {u : J → ℝ}
    (hF : ∀ j, Continuous (F j)) (hu : Summable u) (hb : ∀ j s, ‖F j s‖ ≤ u j) :
    HasSum (fun j => mean g (F j)) (mean g fun s => ∑' j, F j s) :=
  hasSum_mean_of_eventually g hF hu (Eventually.of_forall hb)

theorem mean_tsum {J : Type} {F : J → Sample I → ℝ} {u : J → ℝ}
    (hF : ∀ j, Continuous (F j)) (hu : Summable u) (hb : ∀ j s, ‖F j s‖ ≤ u j) :
    (mean g fun s => ∑' j, F j s) = ∑' j, mean g (F j) :=
  (hasSum_mean g hF hu hb).tsum_eq.symm

theorem continuous_mean {T : Type*} [UniformSpace T] [WeaklyLocallyCompactSpace T]
    {F : T → Sample I → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun t => mean g (F t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact tendsto_mean g (F := F) (Eventually.of_forall (fun a =>
    hF.comp (continuous_const.prodMk continuous_id' : Continuous fun s => (a,s))))
    (Continuous.tendstoUniformly F hF t)

omit [Fintype E] in
theorem continuous_tilt_joint : Continuous (fun p : (I → ℝ) × Sample I => tilt p.1 p.2) :=
  (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
    ((continuous_overlap i).comp continuous_snd)).rexp

theorem continuous_physical (p n : List (Bool × I)) :
    Continuous (fun v : I → ℝ => physical g v p n) :=
  continuous_mean g (F := fun v s => word (spin s) p n * tilt v s)
    (((continuous_word continuous_spin p n).comp continuous_snd).mul continuous_tilt_joint)

theorem continuous_observed (p n : List (Bool × I)) :
    Continuous (fun v : I → ℝ => observed g v p n) :=
  continuous_mean g (F := fun v s => word (folded s) p n * tilt v s)
    (((continuous_word continuous_folded p n).comp continuous_snd).mul continuous_tilt_joint)

theorem continuous_mass : Continuous (mass g) := continuous_physical g [] []

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
