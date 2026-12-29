module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Rule

/-! Changing the initial field unit multiplies every magnetic slot
by a common scalar. The new report is still aligned and repeated. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (center)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (freq : ℝ) (b : Spacing → Spacing) (L : ℕ)

theorem read (σ : SpinConfiguration 2) (i : Site) :
    let a := (b (Meet.Restart.mesh L)).val / (boxUnit hν (Meet.Restart.mesh L)).val
    (sensor (Tagged.tight h freq hψ) hS b L).read σ i =
      Tag.channel e R freq (a • Stair.readings ν 0 L (Tag.menu ψ f) Prod.snd i σ) := by
  intro a
  refine (Vector.sensor_read (Tag.tests ψ f) (Tag.channel e R freq)
    (Tag.channel_continuous e R freq h.continuous) (Tag.tests_zero hψ h.zero) hS b L σ i).trans ?_
  refine congrArg (Tag.channel e R freq) (funext fun k => ?_)
  have he : Bump.scale ν L = (boxUnit hν (Meet.Restart.mesh L)).val := (box_factor hν L).symm
  rw [Pi.smul_apply,smul_eq_mul,Stair.readings,Tag.menu,
    Stair.field_raw ν hS (Tag.tests_zero hψ h.zero k.1),he,← mul_assoc,
    show a * (boxUnit hν (Meet.Restart.mesh L)).val = (b (Meet.Restart.mesh L)).val from
      div_mul_cancel₀ _ (boxUnit hν _).property.ne']
  rfl

theorem calibrated :
    let a := (b (Meet.Restart.mesh L)).val / (boxUnit hν (Meet.Restart.mesh L)).val
    Tag.Calibrated (sensor (Tagged.tight h freq hψ) hS b L) e (freq*a)
      (Stair.window ν L ψ) := by
  intro a σ i
  rw [read hν hS h hψ, Tag.channel, Tag.marginal_response]
  simp only [Tag.Gain.law,mul_assoc]
  rfl

include hν in
theorem repeated :
    Repeated L (sensor (Tagged.tight h freq hψ) hS b L).read := by
  intro σ i
  have he (τ : SpinConfiguration 2) : StatisticalMechanics.shift (Stress.Fixed.Construction.Mesh.Root.Block.center 0 L 0) τ = τ := by
    funext x
    simp only [StatisticalMechanics.shift,Stress.Fixed.Construction.Mesh.Root.Block.center,smul_zero,zero_add]
  rw [read hν hS h hψ,read hν hS h hψ]
  apply congrArg (Tag.channel e R freq)
  funext k
  simp only [Pi.smul_apply,Stair.readings,Stair.field,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
