module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Advance

/-! Insert arbitrary accumulated factors in either half of the quotient reading. Both resulting functionals are actual tests on normal graph measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open Network Network.Flow
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Spherical.Projection.Registration.Model F}
    {r K : ℝ} {f : Graph × Graph → ℝ}

theorem factor {φ : Space M r →ₗ[ℝ] ℝ} (hp : Tested fun x => φ (project M r x))
    (a : Space M r) : Tested fun x => φ (a * project M r x) := by
  obtain ⟨u,rfl⟩ := surjective M r a
  obtain ⟨T,hT⟩ := hp
  obtain ⟨S,hS⟩ := combine_right M r u T
  exact ⟨S,fun x => (hT (combine M r u x)).trans (hS x)⟩

namespace Weight

variable (h : Weight M r K f)

theorem first (v : Space M r) : Tested fun x => h.pair (project M r x) v := by
  obtain ⟨u,rfl⟩ := surjective M r v
  exact left h.table u

theorem second (u : Space M r) : Tested fun x => h.pair u (project M r x) := by
  obtain ⟨v,rfl⟩ := surjective M r u
  exact right h.table v

theorem probe_first (a v y b : Space M r) :
    Tested fun x => (((Interpret.load h.pair a v).flip y).comp
      (LinearMap.mul ℝ _ b)) (project M r x) := by
  refine factor (φ := (Interpret.load h.pair a v).flip y) ?_ b
  exact factor (φ := h.pair.flip (v*y)) (h.first (v*y)) a

theorem probe_second (a v y b : Space M r) :
    Tested fun x => ((Interpret.load h.pair a v y).comp
      (LinearMap.mul ℝ _ b)) (project M r x) := by
  refine factor (φ := Interpret.load h.pair a v y) ?_ b
  exact factor (φ := h.pair (a*y)) (h.second (a*y)) v

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end
