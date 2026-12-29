module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Logarithm
import Mathlib.Tactic.Positivity

/-! Separate the true log weight into a prescribed interior energy,
the mean on the surrounding shell and a remainder. This construction
uses the same shell function at every moment order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset MeasureTheory Reference
open Meet.Reading (project positive)
open Meet.Taylor (loss table)
open Real (log)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ : ℝ} {W V S : Finset Site}

def remainder (p : Letters A) (W : Finset Site) (F : (↥W → A) → ℝ) (y : ↥W → A) :=
  log (entries p W y) - F y

def boundary (p : Letters A) (W S : Finset Site) (F : (↥W → A) → ℝ) :=
  border p W S (remainder p W F)

theorem boundary_moment (hp : ∀ B x, 0 < entries p B x) (W S : Finset Site)
    {k : ℕ} (hk : 0 < k) (F : (↥W → A) → ℝ) :
    (table p hp (W \ S)).mean (fun x => |boundary p W S F x| ^ k) ≤
      (table p hp W).mean (fun y => |remainder p W F y| ^ k) :=
  border_moment hp W S hk _

theorem reconstruct (hκ : 0 < κ) (hp : Lower p κ) (h : W ⊆ V) (hS : S ⊆ W)
    {k : ℕ} (hk : 0 < k) {T : ℝ} (hT : 0 < T) (F : (↥W → A) → ℝ) (G : (↥(V \ S) → A) → ℝ) :
    (table p (positive hp hκ) W).mean
        (fun y => |remainder p W F y - boundary p W S F (project sdiff_subset y)| ^ k) ≤
      2^(k+1) * (2^k * ((table p (positive hp hκ) W).mean
        (fun y => |remainder p W F y| ^ (2*k)) / T^k +
        (2^(k-1) * ((table p (positive hp hκ) V).mean
          (fun x => |log (entries p V x) - F (project h x) - G (project sdiff_subset x)| ^ k) +
          loss κ S ^ k * discrepancy p h S) + (2*T)^k * discrepancy p h S))) := by
  have hnear := compress (positive hp hκ) h hS hk hT (remainder p W F) (amend p h S G)
  have hfar := amend_moment hκ hp h hS hk F G
  exact hnear.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add hfar le_rfl)) (by positivity)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
