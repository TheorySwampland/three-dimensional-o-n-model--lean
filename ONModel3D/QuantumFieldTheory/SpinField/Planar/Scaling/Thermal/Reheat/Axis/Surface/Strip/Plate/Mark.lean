module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Isometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Probe

/-! # A contractive local reading and its placement on a finite section -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate

open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Light.Slab.Plate (Probe Pose)
open Equator.Loop.Time.Light.Slab.Plate.Probe (layers layers_zero layers_one sites)
open Surface.Plane.Speed.Mirror.Assembly renaming kernel → thermalKernel

variable (β : Length.Band) {n : ℕ}

/-- Place the probe on a finite periodic section, with an optional reversal
of the time step. -/
def mark (P : Probe n) (q : Pose) (b d : ℕ+) (hq : Set.InjOn (q.reduce b d) ↑P.region)
    (rev : Bool) : Strip.Angular.Mark β n b d :=
  let X := Strip.Angular.Mark.ofMatrix β (q.reduce b d) P.fit (hq.mono P.sites_subset_region) P.M P.bound
  let Y := if P.bar then X.conj else X
  if rev then Y.reverse else Y

theorem mark_support (P : Probe n) (q : Pose) (b d : ℕ+) (hq : Set.InjOn (q.reduce b d) ↑P.region)
    (rev : Bool) : (mark β P q b d hq rev).support = P.sites.image (q.reduce b d) := by
  cases hb : P.bar <;> cases rev <;>
    simp [mark, hb, Strip.Angular.Mark.ofMatrix, Strip.Angular.Mark.reverse, Strip.Angular.Mark.«conj», sites]

theorem mark_read (P : Probe n) (q : Pose) (b d : ℕ+) (hq : Set.InjOn (q.reduce b d) ↑P.region)
    (rev : Bool) (u v : Flat.Layer n b d) :
    (mark β P q b d hq rev).read u v =
      if rev then read β P (v ∘ q.reduce b d) (u ∘ q.reduce b d)
      else read β P (u ∘ q.reduce b d) (v ∘ q.reduce b d) := by
  let a := Angular.sectionAt (0 : Flat.Section b d) q.a
  have hred : q.reduce b d = Angular.sectionAt a ∘ Angular.changeSite q.e q.σ :=
    funext (q.reduce_eq b d)
  have hq' : Set.InjOn (Angular.sectionAt a ∘ Angular.changeSite q.e q.σ) ↑P.region := hred ▸ hq
  have hratio (x y : Flat.Layer n b d) :
      Chess.ratio (Strip.Flat.layer β n b d) (Angular.matrixPeriod (q.reduce b d) P.fit P.M) x y =
        thermalKernel β P.M (layers (x ∘ q.reduce b d) (y ∘ q.reduce b d)) := by
    rw [hred]
    exact Strip.Angular.ratio_eq_kernel_isometry β a q.e q.σ P.fit hq' P.M
      (layers_zero _ _) (layers_one _ _)
  cases hb : P.bar <;> cases rev <;>
    simp [mark, read, hb, Strip.Angular.Mark.ofMatrix, Strip.Angular.Mark.reverse, Strip.Angular.Mark.«conj», hratio]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate
end
