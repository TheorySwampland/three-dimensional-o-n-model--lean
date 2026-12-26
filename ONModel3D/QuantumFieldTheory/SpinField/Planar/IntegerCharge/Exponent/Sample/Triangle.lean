module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Triangle

/-! At a common separation all three two-point factors in the
split-leg triangle are comparable. Interchanging the two pairs lets
the same estimate act on the weights at the opposite center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open NonGaussian Scaling Scaling.Collision Split

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem control (h : Magnetic ν S z μ Δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {j : ℕ} {P Q : Finset Site}, Cross j P Q →
      ∀ x ∈ Q, ∀ t ∈ Q, Control P (U ν x t) K := by
  obtain ⟨c,C,hc,hC,hpair⟩ := pair h
  refine ⟨C/c,div_pos hC hc,?_⟩
  intro j P Q hsep x hx t _
  refine ⟨nonneg h.free x t, Bridge.fourPoint_comm_right ν x t, ?_⟩
  intro u hu v hv w hw
  obtain ⟨_,_,hl,hh⟩ := hpair j
  have hband := hsep x hx
  have hlo := hl (x-w) (by linarith only [(hband w hw).2, norm_nonneg (x-w)])
  have ht := triangle h.free x t u v w
  rw [show U ν x t w v = U ν x t v w from Bridge.fourPoint_comm_right ν x t w v] at ht
  apply le_of_mul_le_mul_right _ (mul_pos hc (mass_pos h.free j))
  refine (mul_le_mul_of_nonneg_left hlo (nonneg h.free x t u v)).trans (ht.trans ?_)
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (hh _ (hband u hu).1) (nonneg h.free x t v w))
    (mul_le_mul_of_nonneg_left (hh _ (hband v hv).1) (nonneg h.free x t u w))).trans_eq ?_
  field_simp
  ring

theorem swap (ν : State) (P Q : Finset Site) (F G : Weights) :
    reading ν P Q F G = reading ν Q P G F := by
  have h := Finset.sum_comm (s := Q ×ˢ Q) (t := P ×ˢ P)
    (f := fun a b => G 0 a.1 * G 1 a.2 * F 0 b.1 * F 1 b.2 * U ν a.1 a.2 b.1 b.2)
  simp only [Finset.sum_product] at h
  unfold reading
  refine h.trans (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_)
  rw [show U ν x t u v = U ν u v x t from Bridge.fourPoint_swap ν x t u v]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
