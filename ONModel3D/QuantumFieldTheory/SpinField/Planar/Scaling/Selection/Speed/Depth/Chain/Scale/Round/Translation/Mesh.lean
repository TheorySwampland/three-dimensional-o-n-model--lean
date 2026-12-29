module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Translate

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Critical MeasureTheory
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

/-- At the exact odd mesh, translating the test translates the spin configuration
by the integer center of the block. -/
theorem input_shifted_mesh (hS : IsRawField S) (d : Spacing) (L : ℕ)
    (i : Site) (j : Fin 2) (ψ : RealTest) (σ : SpinConfiguration 2) :
    Seed.input ν S p d j (Seed.shifted i ψ) (Real.log (width L)) σ =
      Seed.input ν S p d j ψ (Real.log (width L)) (StatisticalMechanics.shift (Block.center 0 L i) σ) := by
  let a := Speed.spacing (Real.log (width L))
  let b := Block.center 0 L i
  have hw : 0 < (width L : ℝ) := Nat.cast_pos.mpr (width_pos L)
  have ha : a.val = (width L : ℝ)⁻¹ := by
    change Real.exp (-Real.log (width L)) = _
    rw [Real.exp_neg, Real.exp_log hw]
  have hb : Recovery.location a b = embed i := by
    funext k
    change a.val * (b k : ℝ) = (i k : ℝ)
    dsimp only [b]
    rw [ha, Block.center, zero_add, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  have ht := congrArg (fun ω : Field 2 => ω (componentTest (N := 2) j ψ))
    (Recovery.Plane.Embedding.translate_field hS (probeUnit ν S p) a b σ)
  change ((probeUnit ν S p a).val • S a (StatisticalMechanics.shift b σ)) (componentTest (N := 2) j ψ) =
    ((probeUnit ν S p a).val • S a σ)
      (SchwartzMap.compSubConstCLM ℝ (Recovery.location a b) (componentTest (N := 2) j ψ)) at ht
  rw [hb] at ht
  have hg : SchwartzMap.compSubConstCLM ℝ (embed i) (componentTest (N := 2) j ψ) =
      componentTest (N := 2) j (Seed.shifted i ψ) := Seed.translate_component i j ψ
  rw [hg] at ht
  exact congrArg (d.val * ·) ht.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
end
