module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Separable

/-! Assemble sharp speed, time-zero locality, outer regularity,
the split property and separability over a vanishing-mass grid. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace


open Light.Plane (nested nested_le)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open Cone.Physical (translation translation_time translation_vacuum spatial zero_energy)
open Metric

variable (χ : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t U atTop)

local notation "hv" => nested_le U hW
local notation "Ω" => origin χ hv ht
local notation "N" => localNet χ hv ht
local notation "H" => Hilbert χ hv ht
local notation "T" => translation χ hW ht
local notation "C" => time χ hv ht

set_option maxHeartbeats 1300000 in
theorem frame_of_generation (hm : Tendsto (fun i => Real.exp (t i) * Thermal.m (χ i)) U (𝓝 0))
    (hf : Strip.FilterEstimate) (hg : Generation t (realize χ hv ht)) :
    Physical.Frame Ω N T C ∧ Light.Symmetry.Ambient Ω N ∧ TopologicalSpace.SeparableSpace H ∧
      Duality.ExteriorTest χ hv ht := by
  have he : Duality.ExteriorTest χ hv ht := Duality.exterior_test χ hW ht hm hf.exterior
  have hte : Duality.TimedExterior χ hv ht := Duality.timed_exterior χ hW ht hm (Duality.sparse hf)
  have hcy (D : Set ℂ) (hd : IsOpen D) (hn : D.Nonempty) : Cyclic (N D) Ω :=
    Protect.cyclic χ hW ht hg (hte.room hW hd hn)
  have hs := Speed.speed χ hW ht
  have hp := spatial χ hW ht
  have hvac := translation_vacuum χ hW ht
  have hc := translation_time χ hW ht
  have ho : UniqueCFT.Entropy.Notch.Outer N := Far.outer hm hg he hcy
  have hzero := zero_energy χ hW ht
  have hsplit {D E : Set ℂ} (hd : IsOpen D) (hn : D.Nonempty) (he' : IsOpen E)
      (hb : Bornology.IsBounded E) (hi : closure D ⊆ E) :=
    Far.window_tensor hm hg he hcy hs hp hvac hc hzero hd hn he' hb hi
  refine ⟨⟨hg.generated,hs,hp,hcy,hvac,ho,?_⟩,
    ⟨origin_norm χ hv ht,hg.generated,fun hd hdis => he.apart hd hdis,hcy,
      Light.Symmetry.Spatial.of_split hsplit,Far.irreducible hm hg he hcy⟩,?_,he⟩
  · intro s
    simpa only [Lower.Surface.slice, Complex.zero_re, Complex.zero_im] using hc s
  have hb : (ball (0 : ℂ) 1).Nonempty := nonempty_ball.mpr one_pos
  obtain ⟨e,h⟩ := hsplit (E := ball 0 2) isOpen_ball hb isOpen_ball isBounded_ball
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
  exact Planar.Recovery.Plane.Physical.separable_of_split (origin_norm χ hv ht)
    (hcy _ isOpen_ball hb) e (fun X hX => h X hX 1 (one_mem _) Ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
