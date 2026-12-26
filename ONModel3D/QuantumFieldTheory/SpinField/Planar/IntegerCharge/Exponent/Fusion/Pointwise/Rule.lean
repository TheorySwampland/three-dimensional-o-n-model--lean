module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.List.Basic

/-! Transport the symmetries of the full magnetic limit to separated
signed spin configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open Critical Critical.Interaction Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Basic
open scoped Topology ComplexConjugate

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv)

theorem rule (h : Magnetic ν S z μ Δ) : SpinRule (spin ν z) Δ where
  neutral u hi hne := by
    obtain ⟨P,N,rfl⟩ := lists u
    rw [spin_list h (lists_nodup.mp hi), Spot.list_unbalanced h.toInput (lists_nodup.mp hi)
      (by simpa only [Multiset.coe_card] using hne), Complex.ofReal_zero]
  conjugate u hi := by
    obtain ⟨P,N,rfl⟩ := lists u
    have hh := lists_nodup.mp hi
    rw [spin_list h hh, Complex.conj_ofReal, Spot.list_comm h.toInput hh]
    exact spin_list h (List.perm_append_comm.nodup_iff.mp hh)
  euclidean u hi Q hQ b := by
    obtain ⟨P,N,rfl⟩ := lists u
    have hh := lists_nodup.mp hi
    have hf : Function.Injective (fun x : Point 2 => Q.mulVec x + b) :=
      add_left_injective b |>.comp (rotationPointEquiv Q hQ).injective
    rw [spin_push h hh hf, Spot.list_motion h.toInput hQ b hh, spin_list h hh]
  scaling u hi t ht := by
    obtain ⟨P,N,rfl⟩ := lists u
    have hh := lists_nodup.mp hi
    have he := Spot.list_scale h.toInput ⟨t, ht⟩ hh
    dsimp only at he
    rw [spin_push h hh (smul_right_injective (Point 2) ht.ne'), he, spin_list h hh,
      Complex.ofReal_mul, support, Multiset.card_add, Multiset.coe_card, Multiset.coe_card,
      ← Real.rpow_mul_natCast ht.le, neg_mul, mul_comm Δ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
end
