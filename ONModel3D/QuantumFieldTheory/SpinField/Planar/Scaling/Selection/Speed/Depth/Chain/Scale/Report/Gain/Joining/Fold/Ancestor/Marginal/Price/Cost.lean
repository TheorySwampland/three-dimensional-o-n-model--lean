module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Price.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Result
import Mathlib.Tactic.Positivity

/-! The finite volume, the layer price on either panel, and all reciprocal bounds have polynomial growth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Price

open Finset
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {m k N a b : ℕ} {D L c ε : ℝ}

open Growth (constant volume amplitude)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

theorem box_growth : Growth (fun N _ => ((box N).card:ℝ)) := by
  simp only [box_card,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact (((constant (by norm_num : (0:ℝ) ≤ 2)).mul volume).add (constant zero_le_one)).pow _

theorem combined (m : ℕ) : Growth (fun N _ => ((combine N m:ℕ):ℝ)) := by
  simp only [combine,Nat.cast_add,Nat.cast_mul]
  exact (volume.mul (constant (Nat.cast_nonneg _))).add (constant (Nat.cast_nonneg _))

theorem basic (k : ℕ) {f : ℕ → ℕ} (h : Growth (fun N _ => (f N:ℝ))) :
    Growth (fun N D => Sheet.fee k (f N) D) := by
  have hl := ((constant (by norm_num : (0:ℝ) ≤ 8)).mul amplitude).mul
    (((constant zero_le_one).add h).pow 3)
  have hk := constant (by positivity : (0:ℝ) ≤ k+1)
  exact hk.mul (((constant zero_le_one).add (hk.mul hl)).pow (k+1))

theorem cost (k m : ℕ) : Growth (fun N D => Sheet.budget k (combine N m) D) := by
  have hf := basic k (combined m)
  exact hf.add ((constant (by positivity : (0:ℝ) ≤ 2^k*2)).mul
    (((constant zero_le_one).add hf).pow (k+1)))

def multiplier (k N : ℕ) (L D : ℝ) :=
  (k+1:ℝ)*(2*(2*(((box N).card+1:ℝ)*(1+L*D^(k+1)))))

def major (k N : ℕ) (L D : ℝ) :=
  Sheet.fee k N D * ((k:ℝ) * ((1+multiplier k N L D*2*D)^(k+1)*(2*multiplier k N L D)))

theorem multiplier_growth (k : ℕ) (h : 0 < L) : Growth (fun N D => multiplier k N L D) := by
  have h₂ := constant (by norm_num : (0:ℝ) ≤ 2)
  have h₁ := constant (zero_le_one : (0:ℝ) ≤ 1)
  have hv := (box_growth.add h₁).mul (h₁.add ((constant h.le).mul (amplitude.pow (k+1))))
  exact (constant (by positivity : (0:ℝ) ≤ k+1)).mul (h₂.mul (h₂.mul hv))

theorem major_growth (k : ℕ) (h : 0 < L) : Growth (fun N D => major k N L D) := by
  have h₂ := constant (by norm_num : (0:ℝ) ≤ 2)
  have hm := multiplier_growth k h
  have hx := ((constant zero_le_one).add ((hm.mul h₂).mul amplitude)).pow (k+1)
  exact (basic k (f := id) volume).mul ((constant (Nat.cast_nonneg k)).mul (hx.mul (h₂.mul hm)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Price
end
