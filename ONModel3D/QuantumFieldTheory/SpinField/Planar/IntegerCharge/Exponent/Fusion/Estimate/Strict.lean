module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Green
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Zone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Left
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Right

/-! The upper costs hold with strict slack even when the two
mediators share points. The non-strict form is used on the mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {P Q T U : Pair} {H C s t R : ℝ}

theorem strict (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hz : Zone H s t R P Q T U) :
    Strict (padded ν z) P Q T U (cap Δ s) (cap Δ t) (ratio Δ H)
      (left Δ α C s P) (right Δ α C H t R Q) := by
  have hT : T.1 ∈ ends T := by simp [ends]
  have hn := hz.near T.1 hT
  have hne : P.1 ≠ T.1 := by
    intro he
    rw [he, Quad.d_self] at hn
    exact hz.pos.not_ge hn.1
  refine ⟨g_lower h hz.pos hz.scale hne hn.2, left_close h hb hz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact right_in h hb hz (u := U.1) (v := U.2) (by simp [ends]) (by simp [ends])
  · exact fun i hi => left_mixed h hb hz hT hz.order (hz.mid i hi).1
  · exact right_in h hb hz (u := T.1) (v := T.2) (by simp [ends]) (by simp [ends])
  · intro u hu i hi
    have hu' := List.mem_append_left (ends U) hu
    have hi' := List.mem_append_right (ends T) hi
    exact ⟨right_in h hb hz hu' hi', right_in h hb hz hi' hu'⟩
  · exact fun u hu => g_le h hz.pos (hz.near u hu).1
  · exact fun i hi => g_le h hz.middle (hz.mid i hi).1

theorem relax {A : Gram.Table (Point 2)} {a b K L M : ℝ}
    (hs : Strict A P Q T U a b K L M) : Gram.UpperCost A P Q T U a b K L M := by
  obtain ⟨hi,hn,hf,hl,hr,hb,hp,hs'⟩ := hs
  exact ⟨hi.le,hn.le,hf.le,fun i hi => (hl i hi).le,hr.le,
    fun u hu i hi => ⟨(hb u hu i hi).1.le,(hb u hu i hi).2.le⟩,
    fun u hu => (hp u hu).le,fun i hi => (hs' i hi).le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
