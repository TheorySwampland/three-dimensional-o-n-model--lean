module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Rate

/-! The Taylor degree provides the extra power of the physical cutoff
in the sixth moment after restoring the root intensity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology ContDiff
open Grid (Marks)


variable {ν : Grid.Law} {k n j : ℕ} {A h C : ℝ}
    {o : Point 2} {v : Point 2 → Point 2}

/-- This constant depends only on the choice of window, the number of
net intervals per cell, and the smoothness bound of the fixed test. -/
def price (W : Grid.Window) (k j : ℕ) (C : ℝ) : ℝ :=
  let a := Signal.rate (Grid.Net.variancePrice W k)
  let B := max 2 (Grid.Net.variancePrice W k)
  (k:ℝ)^3 * (50000 * C * 2 ^ (j+3) / 4096 * Grid.momentPrice a B (Grid.Net.capacity k) 6)

theorem price_pos (W : Grid.Window) (hk : 4 ≤ (k : ℝ)) (j : ℕ) (hC : 0 < C) :
    0 < price W k j C := by
  have hp := Grid.momentPrice_pos (Signal.rate_pos (Grid.Net.variancePrice W k))
    (show 1 ≤ max 2 (Grid.Net.variancePrice W k) from
      (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)) (Grid.Net.capacity_pos k) 6
  unfold price
  dsimp only
  positivity

theorem residual_control (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hn : 0 < n)
    (hh : 0 < h) (hℓ : 4 ≤ n * h) (hM : 1 ≤ depth A h)
    (hC : 0 ≤ C) (hv : ContDiff ℝ ∞ v)
    (hb : Chain.LocalBound (Flux.rigid v) (Flux.triangle v) o (2 * (h * depth A h)) C j) :
    Control ν (Grid.Net.reach (n*h) (depth A h))
      (residual ν W H k n h (depth A h) o v) (Local.cost j A (price W k j C) 24 h) := by
  let P := Grid.Net.plan W ν H k (n*h) (depth A h)
  let V := residualWeights P (displacement H n) h o v
  have hp := Grid.Net.valid_plan W H hν hk hℓ hM
  have hB : 1 ≤ max 2 (Grid.Net.variancePrice W k) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have hw (t : P.Ω) : Bounded (P.data t) (depth A h)
      (50000 * C * 2 ^ (j+3) * (h * depth A h)^j) (V t) :=
    correction_bound (hp.regular t).center hh hM (displacement_le H hn hℓ t) hC hb
  have hm : ∀ m i b, Measurable fun t => V t m i b :=
    measurable_correction hp.measurable (measurable_displacement H n) hv h o
  have hc := raw_control (V := V) hν hp
    (Grid.Net.table_color W ν H k (n*h) (depth A h)) (Signal.rate_pos _) hB hM
    (by positivity : 0 ≤ 50000 * C * 2 ^ (j+3) * (h * depth A h)^j)
    hw hm (by positivity : 0 ≤ (k:ℝ)^3) (by positivity : 0 < (n:ℝ)*h)
  refine hc.smul (by positivity : 0 ≤ (n:ℝ)^3) (le_of_eq ?_)
  unfold Local.cost Local.width price
  dsimp only
  rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
