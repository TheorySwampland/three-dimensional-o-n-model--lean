module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Limit.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Actual
import Mathlib.Tactic.Linarith

/-! The shrinking cylinder reads the jump at the given
physical heat distance on the prescribed surface. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin Hilbert nested_le)
open Axis.Purity.Insert (Grid Column germ germ_real)
open Axis.Purity.Insert.Rotation (sign π cellValue)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Cylinder (point)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

open Planar.Recovery.Plane (Realization)
open Thermal.Dose.Transport.Physical (heat_time)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open UniqueCFT.Entropy.Pressure (heat)
open Cylinder (Regular cap)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν u t}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π₀ : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π₀ Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (K : Column g) {V : Point 2 → Point 2} {s b τ : ℝ}

local notation "H" => Hilbert hν (nested_le u hW) g.tends
local notation "Ω" => origin hν (nested_le u hW) g.tends
local notation "R" => travel (translation hν hW g.tends)
local notation "U₀" => time R
local notation "κ" => (fun a : ℝ =>
  Equator.Loop.Time.Light.Plane.time hν (nested_le u hW) g.tends ((a:ℂ)*Complex.I))
local notation "P₀" => germ hW K


local notation "p₀" => heat d.space.clock

set_option maxHeartbeats 900000 in
theorem cap_limit (hV : Continuous V) (hs : 0 < s) (he : s = 3*b)
    {A : H →L[ℂ] H} {N : VonNeumannAlgebra H} (hA : A ∈ smooth U₀ N)
    {x : H} (hx : p₀ (s-b) x ∈ orbit U₀)
    (hl : Cylinder.Regular s (s/50) (below hW K V s b x A))
    (hu : Cylinder.Regular s (s/50) (above hW K V s b (p₀ (s-b) x) A)) :
    Tendsto (fun r => Cylinder.cap s r (above hW K V s b (p₀ (s-b) x) A) -
      Cylinder.cap s r (below hW K V s b x A)) (𝓝[>] 0)
      (𝓝 (∫ z : ℂ, plateAt s z • Trace.weight V s (Trace.jump P₀ (p₀ (s-b) x) A Ω) z)) := by
  have hd : 0 < s-b := by linarith
  have eq := heat_time hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale d.space hd.le x
  rw [eq] at hx hu ⊢
  exact Limit.cap_limit hW K hV hA hx hs (by linarith) hd hl hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
