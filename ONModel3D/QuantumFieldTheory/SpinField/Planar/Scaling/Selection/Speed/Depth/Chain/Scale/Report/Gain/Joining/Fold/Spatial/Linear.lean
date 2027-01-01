module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Coefficient

/-! The actual posterior coefficients are linear after restriction of the input,
and the constant coefficient is the ordinary predictor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open WordJet PowerSeries
open Meet.Reading (positive)
open Update.Power (Pair)
open Marginal.Grade (mean quotient)
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine le_combine)
open UniqueCFT.Report (Law)

variable {s : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)

private theorem ordinary {Ω : Type} [Fintype Ω] (p : Law Ω) (H : Ω → Direction)
    (hh : ∀ x, constantCoeff (H x) = 0) (f : Ω → ℝ) :
    coeff 0 (quotient p H (fun x => PowerSeries.C (f x))) = p.mean f := by
  have hu (x : Ω) := Shield.tilt_unit (hh x)
  rw [coeff_zero_eq_constantCoeff_apply,quotient,map_mul,constantCoeff_inv,
    Marginal.Grade.constant_mean p hu,inv_one,mul_one]
  simp only [mean,smul_eq_C_mul,map_sum,map_mul,constantCoeff_C,hu,one_mul]
  rfl

theorem respects (hp : ∀ S x, 0 < entries p S x) (y : ℕ → Pair A s) (d : ℕ)
    (hn : n ≤ N) : Respects (coefficient hc hp y d) hn := by
  intro f g
  funext z
  rw [Pi.sub_apply,← real hc hp y le_rfl,← real hc hp y le_rfl,← real hc hp y hn]
  simp only [projection,quotient,mean,Pi.sub_apply,map_sub,mul_sub,smul_sub,sum_sub_distrib,sub_mul]
  rfl

theorem initial {κ : ℝ} {q : ℕ → Letters A} (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (i : ℕ) (y : ℕ → Pair A s) (f : Test A N) :
    coefficient hc (positive (hq i) hκ) y 0 N N ⟨le_rfl⟩ f = Reverse.predict hc hκ hq N i f := by
  funext z
  rw [← real hc (positive (hq i) hκ) y le_rfl,projection,ordinary _ _ (Marginal.energy_zero _ _)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
