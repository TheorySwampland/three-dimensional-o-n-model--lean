module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Relative
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Fee
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Error
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Result.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law

/-! For four ordered scales the normalized cross term is controlled
by the product of the three consecutive readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Quad (d)
open Gram (physical g f b)
open Estimate
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

variable {H p s t q C B : ℝ} {P Q T U : Pair}

theorem ordered (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hB : Budget Δ α H C B)
    (hP : Shape H P) (hT : Shape H T) (hU : Shape H U) (hQ : Shape H Q)
    (hp : 0 < p) (hs : 0 < s) (ht : 0 < t) (hq : 0 < q)
    (hps : Gap H p s) (hst : Gap H s t) (htq : Gap H t q) :
    |normed (physical ν z) Δ α p s t q P T U Q - combo ν z α p s t q P T U Q| ≤
      charge Δ H B * (s/t)^(2*Δ) := by
  have h₁ := hP.scale hp
  have h₂ := hT.scale hs
  have h₃ := hU.scale ht
  have h₄ := hQ.scale hq
  have hsep := apart h₂ h₃ hst
  have hw := Gram.f_nonneg h (P := s • T) (Q := t • U) (hsep.nodup h₂.sep h₃.sep)
  have hy := scale h hU hQ ht hq htq
  rw [show f (physical ν z) (t • U) (q • Q) = f (physical ν z) (q • Q) (t • U) from
    Cloud.joint_comm h.toRegular h.grid (apart h₃ h₄ htq).disjoint] at hy
  unfold normed combo charge Gram.entry
  rw [← fees Δ α hp hs ht hq]
  exact relative (fee_pos Δ α hp hs) (fee_pos Δ α hs ht) (fee_pos Δ α ht hq)
    hw (value_fee h hb hB h₂ h₃ hst) (error h hb hB h₁ h₂ h₃ h₄ hps hst htq)
    (scale h hP hT hp hs hps) hy (scale h hT hU hs ht hst)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
end
