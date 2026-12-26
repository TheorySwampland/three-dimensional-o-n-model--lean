module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Free

/-! The same oriented charge is used for every mediator. Rounding the
mediators need not be injective, and all entries acquire one common
positive factor from their twelve magnetic legs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open Scaling.Collision NonGaussian QFTInfra.Foundation
open Bridge.Arm (labels_cons labels_nil)

variable {ν : State}

theorem entry_lattice (ν : State) (P Q T U : Site × Site) :
    entry (lattice ν) P Q T U =
      Dipole.corr ν (pairCharge T / pairCharge U) *
        Dipole.corr ν (pairCharge P * pairCharge Q / (pairCharge T * pairCharge U)) := by
  simp only [entry, f, b, lattice_eq, labels_cons, labels_nil, mul_one, pairCharge, mul_assoc]

theorem psd (hν : IsFreeBoundaryState betaChi ν) (P Q : Site × Site) :
    PSD (entry (lattice ν) P Q) := by
  intro J _ x c
  simp only [entry_lattice]
  exact orient hν (pairCharge P * pairCharge Q) J (fun i => pairCharge (x i)) c

theorem entry_read (ν : State) (z : UnitFn) (k : ℕ) (P Q T U : Point 2 × Point 2) :
    entry (read ν z k) P Q T U = (z (Sample.step k)).val ^ 12 *
      entry (lattice ν) (tag k P) (tag k Q) (tag k T) (tag k U) := by
  rw [entry, f_read, b_read, mul_mul_mul_comm, ← pow_add]
  rfl

theorem psd_read (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (k : ℕ)
    (P Q : Point 2 × Point 2) : PSD (entry (read ν z k) P Q) := by
  intro J _ x c
  have hs := psd hν (tag k P) (tag k Q) J (fun i => tag k (x i)) c
  refine (mul_nonneg (pow_nonneg (z (Sample.step k)).property.le 12) hs).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [entry_read, mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
