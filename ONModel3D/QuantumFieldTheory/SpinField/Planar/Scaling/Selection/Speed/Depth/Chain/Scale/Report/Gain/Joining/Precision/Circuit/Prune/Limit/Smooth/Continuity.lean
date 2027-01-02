module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Smooth.Control

/-! Integrate the external positions first. The resulting smeared
kernel is continuous wherever the fixed internal points are separated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth

open MeasureTheory Filter
open QFTInfra.Foundation (Config)
open Stress.Multiple.Expansion.Window (Block)
open Critical.Interaction (Kernel)
open Chain.Scale.Report.Gain.Joining.Spherical.Pressure
open Letter.Period.Magnetic.Initial (smearing)
open scoped Classical Topology

variable {n : ℕ} {b : Block} {K : Kernel 2} {x : Config 2 n}

theorem smeared (hK : Hard.Pointwise K)
    (hc : ∀ k a, ContinuousOn (K k a) {v | Function.Injective v})
    (hb : b.compact) (hi : Function.Injective x) (hd : ∀ i j, x i ∉ tsupport ⇑(b.f j))
    (c : Fin n → Fin 2) :
    Integrable (integrand K b c x) ∧ ContinuousAt (smearing K b n c) x := by
  obtain ⟨d,h⟩ := margin hb hi hd
  obtain ⟨H,hH,hB⟩ := control hK hb d c
  have hx := h.self_of_nhds
  refine ⟨hH.mono' (measurable hc hx c) (hB x hx),?_⟩
  change Tendsto (fun z => ∫ y, integrand K b c z y) (𝓝 x) (𝓝 (∫ y, integrand K b c x y))
  exact tendsto_integral_filter_of_dominated_convergence H
    (h.mono fun _ hh => measurable hc hh c) (h.mono hB) hH (pointwise hc hx c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth
end
