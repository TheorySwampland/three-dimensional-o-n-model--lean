module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import Mathlib.Tactic.Abel

/-! Reverse leg exchange for a specified spin edge, as in
non-gaussianity/mirror/pair.md (3). The opposite positions are
marked by index even if several sites coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open NonGaussian
open NonGaussian.Bridge.Arm
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Removal (mark mark_erase)

variable {ν : State}

/-- Compare the isolated edge a,b with the complete charge word.
Its partners from the other positive labels are the only error. -/
theorem site_reverse (hν : IsFreeBoundaryState betaChi ν) (a b : Site) (p n : List Site) :
    (siteMoment ν [a] [b]).re * (siteMoment ν p n).re ≤
      (siteMoment ν (a::p) (b::n)).re +
        mark (fun t m => (siteMoment ν [t] [b]).re * (siteMoment ν (a::m) n).re) p := by
  have h := Dipole.corr_leg hν (evaluation a / evaluation b) (labels p / labels n) a n (b :: p) (by
    rw [labels_cons]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel)
  have he : evaluation a / evaluation b * evaluation b / evaluation a = 1 := by
    rw [div_mul_cancel,div_self']
  have hx : labels p / labels n * evaluation a / evaluation b = labels (a::p) / labels (b::n) := by
    rw [labels_cons,labels_cons]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [siteMoment_re,siteMoment_re,siteMoment_re,labels_cons,labels_cons,labels_nil,mul_one,mul_one]
  rw [legSum_cons,he,hx,Dipole.corr_one,one_mul] at h
  refine h.trans_eq (congrArg (_ + ·) ?_)
  rw [mark_erase]
  · apply legSum_congr
    intro t ht
    have hp : labels p = evaluation t * labels (p.erase t) :=
      (List.prod_map_erase evaluation ht).symm
    have h₁ : evaluation a / evaluation b * evaluation t / evaluation a = evaluation t / evaluation b := by
      apply Additive.ofMul.injective
      simp only [ofMul_div,ofMul_mul]
      abel
    have h₂ : labels p / labels n * evaluation a / evaluation t =
        labels (a::p.erase t) / labels n := by
      rw [hp,labels_cons]
      apply Additive.ofMul.injective
      simp only [ofMul_div,ofMul_mul]
      abel
    rw [h₁,h₂,siteMoment_re,siteMoment_re,labels_cons t,labels_cons b,labels_nil,mul_one,mul_one]
    rfl
  · intro t m k hmk
    have hmk' : labels m = labels k := (hmk.map evaluation).prod_eq
    rw [siteMoment_re ν (a::m),siteMoment_re ν (a::k),labels_cons,labels_cons,hmk']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
