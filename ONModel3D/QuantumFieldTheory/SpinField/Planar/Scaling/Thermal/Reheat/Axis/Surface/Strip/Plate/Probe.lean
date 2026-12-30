module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Probe

/-! A thermal angular probe on two consecutive layers depends only
on the lower horizontal neighborhood and the marked sites above it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate

open UniqueCFT.Entropy
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Light.Slab.Plate (Probe)
open Equator.Loop.Time.Light.Slab.Plate.Probe (layers layers_zero layers_one)
open Surface.Plane.Speed.Mirror.Assembly renaming kernel → thermalKernel

variable (β : Length.Band) {n : ℕ}

def read (P : Probe n) (u v : Sweep.Site → Angular.Bits n) : ℂ :=
  if P.bar then star (thermalKernel β P.M (layers u v)) else thermalKernel β P.M (layers u v)

theorem read_congr (P : Probe n) {u v u' v' : Sweep.Site → Angular.Bits n}
    (hu : ∀ z ∈ P.region, u z = u' z) (hv : ∀ z ∈ P.sites, v z = v' z) :
    read β P u v = read β P u' v' := by
  have h := Strip.Angular.kernel_local β P.M (σ := layers u v) (τ := layers u' v')
    (fun z hz => by rw [layers_zero, layers_zero, hu z hz])
    (fun z hz => by rw [layers_one, layers_one, hv z hz])
  unfold read
  rw [h]

theorem read_conjugate (P : Probe n) (u v : Sweep.Site → Angular.Bits n) :
    read β P.conjugate u v = star (read β P u v) := by
  cases h : P.bar <;> simp [read, Equator.Loop.Time.Light.Slab.Plate.Probe.conjugate, h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate
end
