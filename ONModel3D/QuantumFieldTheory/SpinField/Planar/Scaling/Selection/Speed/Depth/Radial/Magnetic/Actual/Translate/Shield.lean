module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Exterior
import Mathlib.Tactic.Positivity

/-! A uniform bound on annuli whose widths also pay for a
displacement of at most a quarter of the first radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate

open Finset UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N}
    {b : Word A m × U → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

variable [Fintype A] [Fintype U]

def Shields (P : Precision) (b : Word A m × U → Z)
    (p : Law (Word (Word A m × U) N)) (d k r l : ℕ) : Prop :=
  ∀ i : Fin (d+1), ∀ h : box (7*radius r i.val-l) ⊆ box N,
    Shield p b (2*radius r i.val+l) h (P.E^(2^d*k))

open Reference
open Real (exp)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {hz : ∀ S x, 0 < entries z S x}
    {J : Word A m → Law U} {β : U → A} {c C : ℝ}

theorem shields (hd : Display (blockTable q hq m) J β hz c C)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hr : 16 ≤ r) (hl : 4*l ≤ r) (he : C*exp (-(c*r)) ≤ P.E^(2^d*k)) (N : ℕ) :
    Shields P (β ∘ Prod.snd) (record hq J N) d k r l := by
  intro i hi F hF hR
  have ha := radius_le r i.val
  obtain ⟨g,hg⟩ := hd.shield hi (by omega :
    2*(2*radius r i.val+l)+32 ≤ 7*radius r i.val-l) F hF hR
  refine ⟨g,fun G hG hG' => (hg G hG hG').trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hc.le))) hC).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
