module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Assign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Admit
import Mathlib.Tactic.Positivity

/-! An isolated real linear transfer, including its scalar normalization and the advance cost of the second registration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Atlas Pressure.Geometry Finset Translation.Vacuum
open Spherical.Projection.Registration
open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b : ℕ}
    {A : ℝ} {ha : 0 ≤ A} {u : Finset (Object (Cell (n*b)))}

open Spherical.Projection.Carrier
open Acceleration.Scalar
open Real (exp)

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hn : 0 < n) (hb' : 4 ≤ b) (hb : 0 < b) (hA : 16 ≤ A) (hL : A ≤ 3*M.radius)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U) (hu : u ∈ source n b A ha)
    (y : Finset (Cell n))

variable {i : Finset (Cell (n*b))} (a : Anchor (n*b))

theorem alone {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {D B e c C : ℝ} (hc : 0 < c) (he : 1 ≤ e) (hd : 1 ≤ D)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (L : ℝ)
    (hi : ({.inl i} : Finset (Object (Cell (n*b)))) ∈ source n b A ha)
    (T : W →L[ℝ] W) (hT : ‖T‖ ≤ D * (B * exp (C * i.card) * 2)) :
    let t : Finset (Object (Cell (n*b))) := {.inl i}
    ∃ f : ContinuousMultilinearMap ℂ (fun _ : t => Hull W) (Hull W),
      ‖f‖ ≤ share C L t * multiplier L (c*(e*D)*B*2) ^ t.card ∧
      ∀ x : ↥t → W, f (fun j => embed _ (c⁻¹ • x j)) =
        embed _ (e • T (x ⟨.inl i,mem_singleton_self _⟩)) := by
  let t : Finset (Object (Cell (n*b))) := {.inl i}
  let j : ↥t := ⟨.inl i,mem_singleton_self _⟩
  let : Subsingleton ↥t := ⟨fun x y => Subtype.ext
    ((mem_singleton.mp x.property).trans (mem_singleton.mp y.property).symm)⟩
  let Q := ContinuousMultilinearMap.ofSubsingleton ℝ W W j T
  refine registration hi hc hC (one_le_mul_of_one_le_of_one_le he hd) hB L
    (e • Q) ?_
  have eq : ‖Q‖ = ‖T‖ := ContinuousMultilinearMap.norm_ofSubsingleton j T
  rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans he),eq,
    prod_coe_sort _ (fun v => B * exp (C*(regionOf v).card)),prod_singleton,
    Fintype.card_coe,card_singleton,pow_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left hT (zero_le_one.trans he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
