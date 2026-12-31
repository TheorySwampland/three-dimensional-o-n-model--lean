module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Test
import Mathlib.Tactic.Ring

/-! At positive height the inverted stress on the vacuum is a
linear combination of the nine tensor entries at the inverted point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Critical MeasureTheory Filter NonGaussian
open Axis.Purity.Insert (Grid Column)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le origin)
open Planar.Recovery.Plane (Realization space project common)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation translation_vacuum)
open Thermal.Dose.Transport.Physical (inverse inverse_apply inversion scaling)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open Equator.Quiet.Level.Disk (physical_radius scale_one scale_keeps kelvinChange kelvin_pairs)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (X : Column g)

local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "J" => j c hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le U hW) g.tends
local notation "V" => inverse (inversion d.speed) Θ (scaling d.speed) 0
local notation "R" => travel (translation hν hW g.tends)
local notation "hm₀" => common hν g.raw g.vanishing g.limit hn


open QFTInfra.Foundation (radius)
open Stress.Multiple.Expansion.Window (kelvin)
open Axis.Purity.Insert.Vacuum (packet factor)

variable {g}

theorem law {a : ℝ} (ha : 0 < a) (z : ℂ) :
    (radius (position a z) ^ 6 : ℝ) • wave hW X 0 0 a z =
      V (weighted hW X (rotated (position a z)) (ratio a z * a) (ratio a z • z)) := by
  have hr := ratio_pos ha z
  have hp := mul_pos hr ha
  refine Inversion.ext g c hn hW ?_ ?_ ?_
  · obtain ⟨u,hu⟩ := magnetic c hn hW X 0 0 ha z
    exact ⟨((radius (position a z) ^ 6 : ℝ) : ℂ) • u,by
      rw [map_smul,hu,Complex.coe_smul]⟩
  · obtain ⟨u,hu⟩ := weighted_magnetic c hn hW X (rotated (position a z)) hp (ratio a z • z)
    rw [← hu,physical g c hn hW d X]
    exact Set.mem_range_self _
  intro n l f hf
  have he := covariance X hf (show 0 < position a z 0 by rwa [position_zero]) l
  rw [center] at he
  rw [← Complex.coe_smul,inner_smul_right,matrix g c hn hW X l hf _ _ ha z,
    ← (V).inner_map_map (J (project g.Q (packet g l f))) (V _),d.stage.inverse_twice,
    Inversion.sample g c hn hW d X l hf,testing c hn hW X l (admissible X.Δ hf) _ hp _,
    he,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

theorem pairing {a : ℝ} (ha : 0 < a) (z : ℂ) (v : H) :
    ((radius (position a z) ^ 6 : ℝ) : ℂ) * ⟪v,wave hW X 0 0 a z⟫_ℂ =
      ∑ i, ∑ j, (rotated (position a z) i j : ℂ) *
        ⟪V v,wave hW X i j (ratio a z * a) (ratio a z • z)⟫_ℂ := by
  rw [← inner_smul_right,Complex.coe_smul,law c hn hW d X ha z,
    ← (V).inner_map_map,d.stage.inverse_twice,weighted]
  simp only [inner_sum,inner_smul_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
