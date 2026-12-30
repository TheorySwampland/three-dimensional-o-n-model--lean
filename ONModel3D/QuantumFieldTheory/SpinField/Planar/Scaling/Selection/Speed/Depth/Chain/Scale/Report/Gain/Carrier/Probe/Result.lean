module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint

/-! Vanishing of all finite probes forces all exterior replacements
to coincide. Summing the root cylinders then recovers the original
vector, hence its one-site difference is zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe

open Finset Reference
open Meet.Reading (Hilbert positive)
open Recovery.Letter (Word)
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {κ d D : ℝ} {f : ∀ r, Word A r → ℝ}

theorem zero (hκ : 0 < κ) (hp : Lower p κ) (hh : Homogeneous p)
    (hd : 0 < d) (hf : Decays p 2 d D f) (hz : ∀ j, read hh j f = 0) :
    Carrier.gradient hh f 0 = 0 := by
  let F := root hh f
  let a : A := Classical.choice inferInstance
  have he (b : A) : replace a F = replace b F := by
    refine Spin.word_ext (positive hp hκ) fun S x => sub_eq_zero.mp ?_
    rw [← inner_sub_right]
    exact hz ⟨⟨S,x⟩,a,b⟩
  have heq : replace a F = F := by
    refine (LocalTest.partition {0} (replace a F)).symm.trans
      ((sum_congr rfl ?_).trans (LocalTest.partition {0} F))
    intro x _
    let b := x ⟨0,mem_singleton_self _⟩
    have hx : x = fun _ => b := funext fun i => congrArg x (Subtype.ext (mem_singleton.mp i.property))
    rw [hx,he b]
    exact (replace_spec hκ hp b F).2
  have hm := (replace_spec hκ hp a F).1
  rw [heq] at hm
  rw [← root_gradient hh hd hf]
  exact sub_eq_zero.mpr hm.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe
end
