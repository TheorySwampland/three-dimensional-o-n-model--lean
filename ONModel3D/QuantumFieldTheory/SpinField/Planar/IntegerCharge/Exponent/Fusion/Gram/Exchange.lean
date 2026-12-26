module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Setup
import Mathlib.Tactic.Abel

/-! Two labelled exchanges for six spins. Pairing against a dipole
preserves both groups of two, whereas pairing against the vacuum
removes a single leg. Endpoints are allowed to coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open Scaling.Collision NonGaussian StatisticalMechanics.PhaseDiagram
open XY (evaluation)
open Bridge.Arm (labels_cons labels_nil legSum_cons legSum_nil)
open Dipole (corr corr_leg corr_one)

variable {ν : State}

private theorem reverse_product {a b c d : XY.Charge Site} (ha : a = d) (hb : b = c) :
    corr ν a * corr ν b = corr ν c * corr ν d := by
  rw [ha,hb,mul_comm]

theorem site_rearrange (hν : IsFreeBoundaryState betaChi ν)
    (P : Site × Site) (s : Site) (Q : Site × Site) (t : Site) :
    Rearrange (lattice ν) P s Q t := by
  simp only [Rearrange,j,g,f,lattice_eq,labels_cons,labels_nil,mul_one]
  refine (corr_leg hν _ _ P.2 [s] [Q.2,t] ?_).trans_eq ?_
  · simp only [labels_cons,labels_nil,mul_one]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [legSum_cons,legSum_cons,legSum_nil,add_zero]
  refine congrArg₂ (· + ·) ?_ ?_ <;> apply reverse_product <;>
    apply Additive.ofMul.injective <;> simp only [ofMul_div,ofMul_mul] <;> abel

theorem site_remove (hν : IsFreeBoundaryState betaChi ν)
    (P : Site × Site) (s : Site) (Q : Site × Site) (t : Site) :
    Remove (lattice ν) P s Q t := by
  let p := evaluation P.1 * (evaluation P.2 * evaluation s) /
    (evaluation Q.1 * (evaluation Q.2 * evaluation t))
  have h := corr_leg hν p 1 s [P.1,P.2] [t,Q.1,Q.2] (by
    simp only [p,div_one,labels_cons,labels_nil,mul_one]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel)
  simp only [p,corr_one,mul_one,legSum_cons,legSum_nil,add_zero,one_mul] at h
  simp only [Remove,j,g,f,lattice_eq,labels_cons,labels_nil,mul_one,add_assoc]
  refine h.trans_eq (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)) <;>
    apply reverse_product <;> apply Additive.ofMul.injective <;>
    simp only [ofMul_div,ofMul_mul] <;> abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
