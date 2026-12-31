module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Variation
import Mathlib.Tactic.Linarith

/-! Use a single integrable envelope on the compact separated
support of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection

open Filter Finset MeasureTheory Critical Stress QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress.Geometry
open Stress.Multiple.Expansion.Window (Block Word Valid kelvin kelvin_acts)
open Stress.Shear.Net.Window (Atom)
open Spherical (Data Hall CompactBound)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ d C ε : ℝ}
    {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}

theorem window_bound (w : Word) (s : Data Q K d)
    {Y : Config 2 w.n → ℝ} (hY : Integrable Y)
    (hb : ∀ y, ‖Stress.Shear.Net.Window.mass w.f y‖ * ‖Stress.Insertion.Radial.state (magneticExtension K) d w.l y‖ ≤ Y y)
    (he : 0 < ε) (hm : ∀ y, ‖Stress.Shear.Net.Window.mass (adjusted w Δ d).f y - Stress.Shear.Net.Window.mass w.f y‖ ≤ ε * ‖Stress.Shear.Net.Window.mass w.f y‖) :
    ‖(adjusted w Δ d).vector (magneticExtension K) d - w.vector (magneticExtension K) d‖ ≤
      ε * ∫ y, Y y := by
  change ‖Stress.Multiple.Expansion.Window.window (magneticExtension K) d w.l (adjusted w Δ d).f -
    Stress.Multiple.Expansion.Window.window (magneticExtension K) d w.l w.f‖ ≤ _
  unfold Stress.Multiple.Expansion.Window.window
  rw [← integral_sub
      (Stress.Multiple.Expansion.Window.integrable s.conformal w.l (adjusted w Δ d).valid)
      (Stress.Multiple.Expansion.Window.integrable s.conformal w.l w.valid),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hY.const_mul ε) (.of_forall fun y => ?_)
  change ‖Stress.Shear.Net.Window.mass (adjusted w Δ d).f y • Stress.Insertion.Radial.state (magneticExtension K) d w.l y -
    Stress.Shear.Net.Window.mass w.f y • Stress.Insertion.Radial.state (magneticExtension K) d w.l y‖ ≤ _
  rw [← sub_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_right (hm y) (norm_nonneg _)).trans
    ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left (hb y) he.le))

theorem window_limit {P : I → FieldLaw 2}
    (s : ∀ᶠ i in l, Data (P i) (k i) (δ i))
    (hb : CompactBound l k δ) (hd : Tendsto δ l (𝓝 Δ)) (w : Word) :
    Tendsto (fun i => ‖(adjusted w Δ (δ i)).vector (magneticExtension (k i)) (δ i) -
      w.vector (magneticExtension (k i)) (δ i)‖) l (𝓝 0) := by
  obtain ⟨Y,hY,hb'⟩ := hb.envelope w
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let A := ∫ y, Y y
  have ht : Tendsto (fun u : ℝ => u*A) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,zero_mul] using
      ((continuous_id.tendsto (0:ℝ)).mul_const A).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨u,hu,he⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds hε))).exists
  filter_upwards [s,hb',mass_limit hd w hu] with i hi hy hm
  rw [dist_zero_right,norm_norm]
  exact (window_bound w hi hY hy hu hm).trans_lt he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection
end
