module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup

/-! The second coordinate tends to its limit first. A curried filter
allows its eventual neighborhood to depend on the first coordinate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open Filter
open scoped Topology

variable {ι κ : Type*} {L : Filter ι} {M : Filter κ} {f : ι → κ → ℝ} {g : ι → ℝ} {v : ℝ}

theorem iterated (hg : Tendsto g L (𝓝 v)) (hf : ∀ᶠ i in L, Tendsto (f i) M (𝓝 (g i))) :
    Tendsto (fun x : ι × κ => f x.1 x.2) (L.curry M) (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  filter_upwards [hf, Metric.tendsto_nhds.mp hg _ (half_pos hε)] with i hi hgi
  filter_upwards [Metric.tendsto_nhds.mp hi _ (half_pos hε)] with j hj
  exact (dist_triangle (f i j) (g i) v).trans_lt (add_halves ε ▸ add_lt_add hj hgi)

theorem recover [M.NeBot] (ht : Tendsto (fun x : ι × κ => f x.1 x.2) (L.curry M) (𝓝 v))
    (hf : ∀ᶠ i in L, Tendsto (f i) M (𝓝 (g i))) : Tendsto g L (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hf, eventually_curry_iff.mp (Metric.tendsto_nhds.mp ht _ (half_pos hε))]
    with i hi he
  exact (le_of_tendsto (hi.dist tendsto_const_nhds)
    (he.mono fun _ h => h.le)).trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak
