module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Section

/-! Ultralimits of norms and changes off a large set of rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra

open Filter
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (U : Ultrafilter ι)

theorem norm_vector (x : sections E) :
    Tendsto (fun i => ‖x.val i‖) U (𝓝 ‖vector U x‖) := by
  have h := (Complex.continuous_re.tendsto _).comp (inner_vector U x x)
  simpa only [Function.comp_def, ← RCLike.re_eq_complex_re,← norm_eq_sqrt_re_inner] using h.sqrt

theorem vector_eq {x y : sections E} (h : ∀ᶠ i in U, x.val i = y.val i) :
    vector U x = vector U y := by
  apply sub_eq_zero.mp
  rw [← map_sub,← norm_eq_zero]
  refine tendsto_nhds_unique (norm_vector U (x-y)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with i hi
  change 0 = ‖x.val i - y.val i‖
  rw [hi,sub_self,norm_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra
