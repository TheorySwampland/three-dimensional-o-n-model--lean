module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Ordered.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Wick.Spaced
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Rigidity

/-! Uniform bounds on the actual tube approaches of the joint
magnetic distributions. Every component word has the same base
constant, in the field unit of the chosen law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Ordered

open Critical Critical.Interaction NonGaussian.Pairing Filter
open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open Equator.Rigid (Calibrated line)
open Equator.Magnetic (kernel)
open Thermal.Crossing.Coulomb (Chart)
open ConformalFieldTheory.Ward (ordered_slice)

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {Δ : ℝ}

theorem uniform (hm : Reconstructs Q M W) (hu : Calibrated Q Δ) (ha : 0 < line Q 1)
    (hw : WordBound Q) (hc : Chart (kernel Q)) (hd : 1/2 < Δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n : ℕ, 0 < n → ∀ l : Fin n → Fin 2,
      ∃ F : ComplexConfig 2 n → ℂ, DifferentiableOn ℂ F (forwardTube 2 n) ∧
        HasBoundaryValue F (W n l) ∧ ∀ t : ℝ, 0 < t → ∀ x : Config 2 n,
          ‖F (approach x (steps n) t)‖ ≤ A^n * t^(-(Δ*n)) := by
  obtain ⟨C,hC,hb⟩ := wick_spaced hm hu ha hw hd
  let A := max 1 (C * (2:ℝ)^Δ)
  refine ⟨A,le_max_left _ _,?_⟩
  rintro (_|k) hn l
  · exact (lt_irrefl 0 hn).elim
  obtain ⟨F,hf,_,hlim,hF⟩ := hm.2.2.1 _ l
  have hs := ordered_slice (l := l) (intrinsic hm).1 hf (fun f => (hF f).2)
  refine ⟨F,hf,hlim,fun t ht x => ?_⟩
  let R := C * (t/2)^(-Δ)
  have hR : 0 < R := mul_pos hC (Real.rpow_pos_of_pos (half_pos ht) _)
  have hR' : R ≤ A * t^(-Δ) := by
    unfold R
    rw [Real.div_rpow ht.le zero_le_two,div_eq_mul_inv,
      ← Real.rpow_neg zero_le_two,neg_neg,mul_comm (t^(-Δ)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)
  have h := read hc ht hR (fun n l x => hb n l x _ (half_pos ht)) l hf hs x
  refine h.trans ((pow_le_pow_left₀ hR.le hR' _).trans_eq ?_)
  rw [mul_pow,← Real.rpow_mul_natCast ht.le,neg_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Ordered
