module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! For a positive product test the contribution of the discarded cells
is bounded by the corresponding loss for an integrable comparison density.
Both densities are read on the retained cells by ordinary integration. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open FirstZero.Ball (RealWord integrate reading)
open NonGaussian.Wick.Contact (exists_window)
open scoped Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {n : ℕ}
    {f : Fin n → RealTest} {r : ℝ}

namespace Partition

theorem sum_integrate (w : Partition f r) {G : Config 2 n → ℝ}
    (hi : ∀ g : Fin n → RealTest, Integrable (fun x => G x * ∏ i, g i (x i))) :
    (∑ a ∈ w.indices, integrate G (w.piece a)) = integrate G f := by
  unfold integrate
  rw [← integral_finsetSum _ (fun a _ => hi (w.piece a))]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp only [← Finset.mul_sum, w.sum_product])

theorem retained_tendsto {G : Config 2 n → ℝ}
    (hi : ∀ g : Fin n → RealTest, Integrable (fun x => G x * ∏ i, g i (x i)))
    {R : ℕ → ℝ} (hr : Tendsto R atTop (𝓝 0)) (p : ∀ k, Partition f (R k)) :
    Tendsto (fun k => ∑ a ∈ (p k).retained, integrate G ((p k).piece a)) atTop
      (𝓝 (integrate G f)) := by
  have hc (k : ℕ) : Integrable (fun x => G x * (p k).cut x) := by
    simp only [cut, Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => hi ((p k).piece a)
  have hl : ∀ᵐ x : Config 2 n ∂volume,
      Tendsto (fun k => G x * (p k).cut x) atTop (𝓝 (G x * ∏ i, f i (x i))) :=
    (cut_tendsto hr p).mono fun x hx => hx.const_mul (G x)
  have hb (k : ℕ) : ∀ᵐ x : Config 2 n ∂volume,
      ‖G x * (p k).cut x‖ ≤ ‖G x * ∏ i, f i (x i)‖ := by
    filter_upwards with x
    have hp := (p k).cut_nonneg x
    have hle := (p k).cut_le x
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hp, Real.norm_of_nonneg (hp.trans hle)]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  refine (tendsto_integral_of_dominated_convergence _ (fun k => (hc k).aestronglyMeasurable)
    (hi f).norm hb hl).congr fun k => ?_
  simp only [cut, Finset.mul_sum]
  exact integral_finsetSum _ fun a _ => hi ((p k).piece a)

end Partition

/-- A positive upper bound on the full moments controls the omitted
terms even though only the retained terms can be evaluated by separation. -/
theorem integral_nonneg (hm : RepresentsMoments μ M) (hs : RepresentsSeparated M K)
    (l : Fin n → Fin 2) (W : Config 2 n → ℝ)
    (hi : ∀ g : Fin n → RealTest, Integrable (fun x => K n l x * ∏ i, g i (x i)))
    (hw : ∀ g : Fin n → RealTest, Integrable (fun x => W x * ∏ i, g i (x i)))
    (hb : ∀ g : Fin n → RealTest, (∀ i x, 0 ≤ g i x) →
      0 ≤ RealWord μ l g ∧ RealWord μ l g ≤ integrate W g)
    (hc : ∀ i, HasCompactSupport ⇑(f i)) (hp : ∀ i x, 0 ≤ f i x) :
    RealWord μ l f = integrate (K n l) f := by
  let R (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  have hr : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let p (k : ℕ) : Partition f (R k) :=
    fun i => (exists_window (hp i) (hc i) (show 0 < R k by unfold R; positivity)).some
  have he (k : ℕ) (a : Fin n → Site) (ha : a ∈ (p k).retained) :
      integrate (K n l) ((p k).piece a) = RealWord μ l ((p k).piece a) :=
    (reading hm hs l _ ((p k).compact a) ((p k).separated_of_mem ha)).symm
  have ht := Partition.retained_tendsto hi hr p
  have hu := Partition.retained_tendsto hw hr p
  apply le_antisymm
  · suffices h : integrate W f - integrate (K n l) f ≤ integrate W f - RealWord μ l f by
      linarith
    refine le_of_tendsto' (hu.sub ht) fun k => ?_
    have hm' : (∑ a ∈ (p k).indices, RealWord μ l ((p k).piece a)) = RealWord μ l f :=
      (p k).sum_moment hm l
    rw [← (p k).sum_integrate hw, ← hm', Finset.sum_congr rfl (he k),
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum_of_subset_of_nonneg (p k).retained_subset fun a _ _ =>
      sub_nonneg.mpr (hb _ ((p k).nonneg a)).2
  · refine le_of_tendsto' ht fun k => ?_
    rw [Finset.sum_congr rfl (he k)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (p k).retained_subset fun a _ _ =>
      (hb _ ((p k).nonneg a)).1).trans_eq ((p k).sum_moment hm l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
