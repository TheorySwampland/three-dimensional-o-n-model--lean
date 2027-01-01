module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Residual
import Mathlib.Tactic.Abel

/-! If the logarithmic difference is small after removing the known exterior, then conditioning against either density gives the same readout to that accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut

open Finset PowerSeries WordJet WordJet.Refine UniqueCFT.Report Reference Marginal
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance hiding weight
open Update (Layers)
open Meet.Taylor (table)
open Word.Survey (Sheet)
open Real (exp)
open scoped Classical

variable {A : Type} {k N n r : ℕ} {D δ : ℝ}
    {H : ℕ → Layers A}

def rest (H : ℕ → Layers A) (N n : ℕ) (y : Word A (4*N)) :=
  total H N n y - total H N (4*N/16) y

theorem rest_zero (H : ℕ → Layers A) (N n : ℕ) (y : Word A (4*N)) :
    constantCoeff (rest H N n y) = 0 := by rw [rest,map_sub,total_zero,total_zero,sub_zero]

theorem split (H : ℕ → Layers A) (N n : ℕ) (y : Word A (4*N)) :
    Marginal.weight H (4*N) y -
      Shield.density univ (term H N n) y * Shield.tilt (outside H N y) =
    Marginal.weight H (4*N) y * (1 - Shield.tilt (rest H N n y)) := by
  have he : energySeries H (4*N) y + rest H N n y = total H N n y + outside H N y := by
    unfold rest outside
    abel
  change Shield.tilt _ - Shield.tilt (total H N n y) * _ = Shield.tilt _ * _
  rw [mul_sub,mul_one,← Shield.tilt_add (energy_zero ..) (rest_zero ..),he,
    Shield.tilt_add (total_zero ..) (outside_zero ..)]

variable {Ω I : Type} [Fintype Ω] (p : Law Ω) {V W L f : Ω → Direction}
    {E M B : ℝ}

theorem identity (U : Ω → Direction) (x : Ω) :
    project univ p.mass id U x = U x := by
  rw [WordJet.Refine.project,WordJet.Refine.mean]
  simp only [id_eq,sum_filter,sum_ite_eq',mem_univ,ite_true]
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (p.positive x).ne',map_one,one_mul]

theorem unchanged (hw : ∀ x, constantCoeff (W x) = 1) (f : Ω → Direction) :
    conditional p.mass id W f = f := by
  funext x
  rw [conditional,identity,identity,mul_comm (W x),mul_assoc,
    PowerSeries.mul_inv_cancel _ (by rw [hw];exact one_ne_zero),mul_one]

theorem change {b : Ω → I}
    (hv : ∀ x, constantCoeff (V x) = 1) (hw : ∀ x, constantCoeff (W x) = 1)
    (hl : ∀ x y, b x = b y → L x = L y)
    (hE : BoundedJet p k 8 E (fun x => V x - W x*L x))
    (hM : BoundedJet p k 32 M W)
    (hI : ∀ {Y : Type} (a : Ω → Y),
      BoundedJet p k 16 B (fun x => (project univ p.mass a W x)⁻¹))
    (hP : BoundedJet p k 4 B (fun x => (project univ p.mass b V x)⁻¹))
    (hf : BoundedJet p k 32 1 f) :
    BoundedJet p k 2 (E*(M*1*B + M*1*B)*B)
      (fun x => conditional p.mass b V f x - conditional p.mass b W f x) := by
  have he : (fun x => conditional p.mass b V f x - conditional p.mass b W f x) =
      error p.mass id b W V L f := by
    funext x
    have hh := change_weight (e := id) (c := b) p.positive (fun x y h => congrArg b h) hw hv hl f x
    rw [unchanged p hw] at hh
    rw [hh,add_sub_cancel_left]
  rw [he]
  refine change_gross (by decide) ?_ hM (hI id) (hI b) hP hf
  simp only [identity]
  exact hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut
end
