module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Half
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A purely spatial sphere orthogonal to the disk commutes with the
modular rotation on the entire homogeneous space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
variable {σ R b : ℝ}

def Short (t : ℝ) := 0 < 1+2*t ∧ t < 1 ∧ 0 < 1-t^2

theorem short : ∀ᶠ t in 𝓝 (0:ℝ), Short t := by
  have hp : Continuous (fun t : ℝ => 1+2*t) := continuous_const.add (continuous_const.mul continuous_id)
  have hq : Continuous (fun t : ℝ => 1-t^2) := continuous_const.sub (continuous_id.pow _)
  exact ((hp.tendsto 0).eventually_const_lt (by norm_num : (0:ℝ)<1+2*0)).and
    ((eventually_lt_nhds zero_lt_one).and ((hq.tendsto 0).eventually_const_lt
      (by norm_num : (0:ℝ)<1-0^2)))

theorem preserved (hi : i ≠ 0) (a b : ℝ) (z : Coord) :
    amount i a (time b z) = amount i a z := by
  have he : (time b z).p i = z.p i := by
    fin_cases i
    · exact (hi rfl).elim
    · rfl
    rfl
  rw [amount,he]
  simp only [amount,time]
  ring

theorem commute (hi : i ≠ 0) (a b : ℝ) (z : Coord) :
    reflectAt i a (time b z) = time b (reflectAt i a z) := by
  refine Coord.ext ?_ ?_ ?_
  · change (time b z).unit + amount i a (time b z) = _
    rw [preserved hi]
    simp only [time,reflectAt,Pi.add_apply,Pi.smul_apply,component,ite_eq_right (Ne.symm hi)]
    ring
  · change (time b z).sq + amount i a (time b z) = _
    rw [preserved hi]
    simp only [time,reflectAt,Pi.add_apply,Pi.smul_apply,component,ite_eq_right (Ne.symm hi)]
    ring
  change (time b z).p + (a*amount i a (time b z)) • axis i = _
  rw [preserved hi]
  ext j
  fin_cases j <;> simp [time,reflectAt,component,Ne.symm hi]

theorem cell_commute (hi : i ≠ 0) (ht : Short t) (hb : 0 < 1+cos b) (z : Coord) :
    cell i 1 t (cell 0 (-1) (half b) z) = cell 0 (-1) (half b) (cell i 1 t z) := by
  rw [← time_cell hb,← time_cell hb,← double ht.1 ht.2.2,← double ht.1 ht.2.2,
    commute hi,commute hi]

theorem normalized_commute (hR : 0 < R) (hi : i ≠ 0) (ht : Short t)
    (hb : 0 < 1+cos b) (z : Coord) :
    normalized i 1 R t (normalized 0 (-1) R (half b) z) =
      normalized 0 (-1) R (half b) (normalized i 1 R t z) := by
  have he (x : Coord) : scale (1/R) (scale R x) = x := by
    simpa only [one_div,inv_inv] using scale_cancel (inv_pos.mpr hR) x
  simp only [normalized,Function.comp_apply,he,cell_commute hi ht hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
