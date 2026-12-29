module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote

/-! # The stabilizer and the translations of the physical plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Light.Plane (nested_le origin localNet Hilbert)
open Recovery.Plane (Realization)
open Recovery.Plane.Embedding (j)
open UniqueCFT.Modular.Table (translation)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "H" => Hilbert hν (nested_le U hW) (ht.mono_left hu)
local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)
local notation "J" => j r hν hS ha hl hn hu (nested_le U hW) ht he
local notation "τ" => Recovery.Plane.Cone.Physical.translation hν hW (ht.mono_left hu)

include hS ha hl hn he in
theorem ambient : Ambient Ω N where
  norm := Plane.origin_norm ..
  generated := (Recovery.Plane.Physical.generation hν hS ha hl hn hu hW ht he).generated
  localize := Lower.Surface.ExteriorTest.apart
    (Lower.Duality.exterior_actual hν hW (ht.mono_left hu))
  cyclic := Recovery.Plane.Physical.cyclic hν hS ha hl hn hu hW ht he
  spatial := Spatial.of_split (Recovery.Plane.Physical.tensor hν hS ha hl hn hu hW ht he)
  scalar := Recovery.Plane.Physical.irreducible hν hS ha hl hn hu hW ht he

/-- Physical translations preserve the magnetic image and transport
every local algebra. Thus each magnetic stabilizer commutes with them. -/
theorem parallel {D : VonNeumannAlgebra H} (m : Magnetic Ω N J D)
    (u : stabilizer N J) (y : ℂ) (x : H) :
    u.val ((τ).op (UniqueCFT.Geometry.Pulse.plane y) x) = (τ).op (UniqueCFT.Geometry.Pulse.plane y) (u.val x) := by
  let T := fun w : ℂ => translation τ (UniqueCFT.Geometry.Pulse.plane w)
  refine m.parallel (ambient hν hS ha hl hn hu hW ht he) T ?_ ?_ ?_ ?_ u y x
  · intro v
    refine continuous_iff_continuousAt.mpr fun w => ?_
    have hlim : Tendsto (fun w' => -UniqueCFT.Geometry.Pulse.plane w + UniqueCFT.Geometry.Pulse.plane w') (𝓝 w) (𝓝 0) := by
      simpa only [neg_add_cancel] using (UniqueCFT.Geometry.Pulse.continuous_plane.tendsto w).const_add (-UniqueCFT.Geometry.Pulse.plane w)
    have h₁ := (((τ).op (UniqueCFT.Geometry.Pulse.plane w)).continuous.tendsto v).comp ((τ).tendsto_op hlim v)
    change Tendsto (fun y => (τ).op (UniqueCFT.Geometry.Pulse.plane y) v) (𝓝 w)
      (𝓝 ((τ).op (UniqueCFT.Geometry.Pulse.plane w) v))
    simpa only [Function.comp_def,← mul_apply_eq_comp,← (τ).add,add_neg_cancel_left] using h₁
  · apply LinearIsometryEquiv.ext
    intro v
    change (τ).op 0 v = v
    rw [(τ).zero]
    rfl
  · rintro a _ ⟨v,rfl⟩
    exact ⟨_,(Equator.Rigid.Special.Axis.MagneticNet.j_shift r hν hS ha hl hn hu hW ht he a v).symm⟩
  · intro w C hC
    let E := (· + (-w)) ⁻¹' C
    have hE : IsOpen E := hC.preimage (continuous_id.add continuous_const)
    have heq : (· + w) ⁻¹' E = C := by
      ext z
      simp only [E,Set.mem_preimage,add_assoc,add_neg_cancel,add_zero]
    refine ⟨E,hE,?_⟩
    have h := Recovery.Plane.Cone.Physical.spatial hν hW (ht.mono_left hu) w E hE
    rw [heq] at h
    exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
