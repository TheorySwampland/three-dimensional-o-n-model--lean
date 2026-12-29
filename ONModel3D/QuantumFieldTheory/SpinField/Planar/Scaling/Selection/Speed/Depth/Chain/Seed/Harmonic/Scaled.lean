module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Unit

/-! A rescaled entrance is an actual lattice sensor, even when
the entrance channel differs from the subsequent update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Topology

variable {I A : Type} [Fintype I] [Fintype A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}

def scaled (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : I → RealTest)
    (T : Tag.Vector I → Law A) (hT : ∀ a, Continuous fun x => (T x).mass a)
    (a : ℝ) (L : ℕ) : Sensor A 0 L :=
  Stair.sensor ν 0 L (fun k : I × Fin 2 => f k.1) Prod.snd
    (fun x => T (a • x)) (fun y => (hT y).comp (show Continuous (fun x : Tag.Vector I => a • x) by fun_prop))

variable (f : I → RealTest) (T : Tag.Vector I → Law A)
    (hT : ∀ a, Continuous fun x => (T x).mass a)

omit [Fintype I] in
theorem scaled_repeated (a : ℝ) (L : ℕ) : Repeated L (scaled ν f T hT a L).read := by
  intro σ i
  have he (τ : SpinConfiguration 2) : StatisticalMechanics.shift (Block.center 0 L 0) τ = τ := by
    funext x
    simp only [StatisticalMechanics.shift,Block.center,smul_zero,zero_add]
  simp only [scaled,Stair.sensor]
  apply congrArg T
  funext k
  simp only [Pi.smul_apply,Stair.readings,Stair.field,he]

omit [Fintype I] in
theorem scaled_aligned (ψ : RealTest) (e : Tag.Gain) (freq a : ℝ) (L : ℕ) :
    Tag.Aligned L (scaled ν (Tag.tests ψ f) (Tag.channel e T freq)
      (Tag.channel_continuous e T freq hT) a L).read := by
  suffices Tag.Calibrated (scaled ν (Tag.tests ψ f) (Tag.channel e T freq)
      (Tag.channel_continuous e T freq hT) a L) e (freq*a)
      (Stair.window ν L ψ) from this.aligned
  intro σ i
  simp only [scaled,Stair.sensor,Tag.channel,Tag.marginal_response,Tag.Gain.law,mul_assoc]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem scaled_mass (hf : ∀ i, Stair.Interior (f i)) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (p : RealTest) (c : Spacing) (L N : ℕ) (v : Word A N) :
    (scaled ν f T hT (ratio hν S p c L) L).mass ν v =
      Reference.entries ((Vector.reader f T hT).sensor.draw
        (law ν S (scale ν S p c) (Meet.Restart.mesh L))) (box N) v := by
  rw [← sensor_mass (Vector.tight f T hT hf) hS L v]
  refine Meet.Restart.mass_eq (fun σ => funext fun i => ?_) ν v
  refine Eq.trans ?_ (Vector.sensor_read f T hT hf hS _ L σ i).symm
  simp only [scaled,Stair.sensor]
  apply congrArg T
  funext k
  have he : Bump.scale ν L = (boxUnit hν (Meet.Restart.mesh L)).val := (box_factor hν L).symm
  simp only [Pi.smul_apply,smul_eq_mul,Stair.readings,Stair.field_raw ν hS (hf k.1),he,ratio,
    ← mul_assoc,div_mul_cancel₀ _ (boxUnit hν _).property.ne']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
