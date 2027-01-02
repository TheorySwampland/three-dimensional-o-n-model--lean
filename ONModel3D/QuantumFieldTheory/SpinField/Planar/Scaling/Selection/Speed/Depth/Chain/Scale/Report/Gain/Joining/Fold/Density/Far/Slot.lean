module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Tangent

/-! Recover an inserted conditional covariance by finite interpolation of actual energy differences. The unperturbed response cancels identically. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far

open Finset Reference UniqueCFT.Report
open Actual.Update
open Actual.Update.Ring
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Reading.Orbit.Insertion (Degree)
open Real (exp)
open scoped Classical

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open PowerSeries (coeff)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Filter NonGaussian MeasureTheory

variable {A U : Type} {m N n r d s k : ℕ} {P : Precision} {δ D c C ρ : ℝ}
    {H : Layers A} {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}

open Potential.Posterior (norm_scale norm_sum)
open Actual.Reverse (normAt)
open Potential.Variation (connected response_scale)
open Actual.Update.Power (extensive)
open Meet.Correction (response_smul)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x)

open Actual.Update.Power (Form weight)
open Potential.Variation (successor)

private theorem row_form {Ω : Type} [Fintype Ω] (p : Law Ω) (g : Ω → ℝ) (d : ℕ) :
    Form d (fun D : Ω → ℝ => coeff d (Meet.Taylor.response p D g)) := by
  intro I _ v
  let L := Meet.Coefficient.row p d
  refine ⟨fun w => L (fun i => v (w i)) g,fun a => ?_⟩
  dsimp only
  rw [← Meet.Coefficient.row_apply]
  have he := L.map_sum (α := fun _ => I) (fun _ i => a i • v i)
  have hs := congrArg (fun T : Meet.Coefficient.TestDual Ω => T g) he
  simp only [_root_.sum_apply] at hs
  refine hs.trans (sum_congr rfl fun j _ => ?_)
  rw [L.map_smul_univ (fun i => a (j i)) (fun i => v (j i)),_root_.smul_apply]

private theorem constant_extract (n : ℕ) (a : ℝ) :
    Actual.Update.Power.extract n 1 (fun _ => a) = 0 := by
  have h := Actual.Update.Power.weight_power (Nat.zero_le n) 1
  simp only [pow_zero,mul_one,ite_eq_right Nat.zero_ne_one] at h
  rw [Actual.Update.Power.extract]
  simp only [smul_eq_mul,← sum_mul,h,zero_mul]

private theorem extract_slot {Ω : Type} [Fintype Ω] (p : Law Ω) (D v g : Ω → ℝ) (d : ℕ) :
    coeff d (connected p D v g) =
      Actual.Update.Power.extract (d+1) 1 (fun t =>
        coeff (d+1) (Meet.Taylor.response p (D+t • v) g) -
        coeff (d+1) (Meet.Taylor.response p D g)) := by
  have ht := (successor p D v g d).unique
    (Potential.Variation.tangent (row_form p g (d+1)) le_rfl D v)
  simp only [Actual.Update.Power.extract,smul_sub,sum_sub_distrib]
  rw [ht]
  exact (sub_eq_self.mpr (constant_extract _ _)).symm

def slot (N d : ℕ) (E B F : Word A (combine N m) → ℝ) (z : Word A N) :=
  coeff d (connected
    ((table q hq (box (combine N m))).posterior (kernel (Meet.Terminal.support hc N)) z) E B F)

omit [Nonempty A] in
theorem slot_eq (N d : ℕ) (E B F : Word A (combine N m) → ℝ) :
    slot hc hq N d E B F = ∑ i ∈ range (d+2),
      Actual.Update.Power.weight (d+1) 1 i • delta hc hq N (d+1) E ((i:ℝ) • B) F := by
  funext x
  simp only [slot,extract_slot,Actual.Update.Power.extract,Finset.sum_apply,Pi.smul_apply,
    delta,Pi.sub_apply,row]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far
end
