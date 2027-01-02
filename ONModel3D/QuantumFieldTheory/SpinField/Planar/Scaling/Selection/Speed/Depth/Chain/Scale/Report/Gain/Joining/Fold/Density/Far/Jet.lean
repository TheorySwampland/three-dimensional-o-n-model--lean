module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Charge

/-! The marked posterior is bilinear in its two tests. Its coefficient on real tests is a finite sum of ordinary measured response slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far

open Finset Reference PowerSeries WordJet Filter MeasureTheory NonGaussian
open Actual Actual.Update
open Actual.Ancestor.Marginal (energySeries)
open Actual.Ancestor.Marginal.Grade (quotient)
open Actual.Update.Power (Pair)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Potential.Posterior (norm_scale norm_sum crop Envelope tableAt channel)
open Actual.Reverse (normAt)
open Backward (covariance)
open Actual.Jet (curve)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N n r d s k j u : ℕ} {δ D E ρ : ℝ}
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (y : ℕ → Pair A u)

def real (h : n ≤ N) (G : Word A (combine N m) → ℝ) (f : Word A n → ℝ) (j : ℕ) :=
  fun z => coeff j (covariance hc hq y N (fun x => C (G x))
    (crop (h.trans (le_combine N m)) (fun x => C (f x))) z)

theorem covariance_product (G F : Word A (combine N m) → Direction) (z : Word A N) :
    covariance hc hq y N G F z =
      product ((tableAt (m := m) hq N).posterior (channel hc N) z)
        (energySeries (fun i => (y i).1) (combine N m)) G F := by
  simp only [product,quotient,Actual.Ancestor.Marginal.Grade.mean,smul_eq_C_mul]
  rfl

theorem real_eq (h : n ≤ N) (G : Word A (combine N m) → ℝ) (f : Word A n → ℝ) (j : ℕ) :
    real hc hq y h G f j =
      ∑ d ∈ range (j+1), ∑ t ∈ range (j^2+1), Actual.Update.Power.weight (j^2) j t •
        slot hc hq N d (energy (curve y j t).1 (combine N m)) G
          (f ∘ Recovery.Layer.Band.Tree.extract (h.trans (le_combine N m))) := by
  funext z
  rw [real,covariance_product]
  let p := (tableAt (m := m) hq N).posterior (channel hc N) z
  have he := connected_eq p (energySeries (fun i => (y i).1) (combine N m))
    (Actual.Ancestor.Marginal.energy_zero _ _) G
    (f ∘ Recovery.Layer.Band.Tree.extract (h.trans (le_combine N m))) j
  simpa only [Actual.Update.Power.extract,Potential.Cell.path_eq,Finset.sum_apply,
    Pi.smul_apply,slot] using! he

theorem covariance_eq (h : n ≤ N) (G : Word A (combine N m) → Direction)
    (f : Word A n → Direction) (j : ℕ) :
    (fun z => coeff j (covariance hc hq y N G (crop (h.trans (le_combine N m)) f) z)) =
      ∑ a ∈ range (j+1), ∑ b ∈ range (j-a+1),
        real hc hq y h (fun x => coeff a (G x)) (fun x => coeff b (f x)) (j-a-b) := by
  funext z
  simp only [Finset.sum_apply,real,covariance_product]
  rw [Far.split]
  refine sum_congr rfl fun a _ => ?_
  rw [product_swap,Far.split]
  refine sum_congr rfl fun b _ => ?_
  rw [product_swap]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far
end
