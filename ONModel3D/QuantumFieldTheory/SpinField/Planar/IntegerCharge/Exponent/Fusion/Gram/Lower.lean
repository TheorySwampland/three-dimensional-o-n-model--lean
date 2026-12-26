module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Site

/-! In the reverse group comparison a crossing joins one of the two
labels of each mediator. Keeping all four choices also covers repeated
sites, with the actual six-spin moment for each remaining word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open NonGaussian Scaling.Collision
open Scaling.Collision.Group.Word (site loss)
open Removal (mark mark_cons)
open Bridge.Arm (labels_cons labels_nil)

variable {ν : State}

private theorem mark_pair (F : Site → List Site → ℝ) (s t : Site) :
    mark F [s,t] = F s [t] + F t [s] := by
  rw [mark_cons, mark_cons]
  simp [mark]

private theorem remaining (hν : IsFreeBoundaryState betaChi ν) (P Q : Site × Site) (s t : Site) :
    (siteMoment ν [t,Q.1,Q.2] [P.1,P.2,s]).re = j (lattice ν) P s Q t := by
  rw [siteMoment_symm hν, j, lattice, siteMoment_re, siteMoment_re]
  simp only [labels_cons, labels_nil, mul_one]
  ac_rfl

theorem site_down (hν : IsFreeBoundaryState betaChi ν) (P Q T U : Site × Site) :
    Down (lattice ν) P Q T U := by
  have h := (site hν [T.1,T.2] [P.1,P.2] [U.1,U.2] [Q.1,Q.2] rfl).lower
  simp only [loss, mark_pair, List.cons_append, List.nil_append, remaining hν P Q] at h
  rw [siteMoment_symm hν [T.1,T.2], siteMoment_symm hν [U.1,U.2],
    siteMoment_symm hν [T.1,T.2,U.1,U.2]] at h
  simpa only [Down, f, b, g, j, lattice, add_assoc] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
