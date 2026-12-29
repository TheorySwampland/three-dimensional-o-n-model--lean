module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Vertical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Bound

/-! Compare the long forward displacement to the microscopic
central difference in the original reflected norm. All three
components have exactly the same integer displacement length, so
its ratio to the nominal length multiplies the full divergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap

open Filter NonGaussian MeasureTheory
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed.Shell (mirror mirror_nonneg mirror_smul)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open QFTInfra.LatticeMaximalCorrelation (incr shift_shift shift_sub shift_zero)
open QFTInfra.LatticeMaximalCorrelation renaming shift → shiftReading
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open NonGaussian.Threshold (free_at_chi)

variable {n w h : ℕ} {u : ℝ} {X : Probe}

def jump (j : Fin 3) (w : ℕ) : Site := Pi.single j (w:ℤ)

theorem jump_mem (j : Fin 3) (w : ℕ) : jump j w ∈ box w := by
  rw [Critical.mem_box_norm,jump,Pi.norm_single,Int.norm_natCast]

theorem linear (j : Fin 3) (w : ℕ) (X : Probe) :
    linearPart (jump j w) X = (w:ℝ) • incr (Displacement.step j) X := by
  rw [linearPart,Finset.sum_eq_single j]
  · simp [jump]
  · intro i _ hi
    simp [jump,Pi.single_eq_of_ne hi]
  simp

def defect (j : Fin 3) (u : ℝ) (w : ℕ) (X : Probe) :=
  u⁻¹ • incr (jump j w) X - ((w:ℝ)/u) • central j X

def shiftedSecond (j : Fin 3) (X : Probe) :=
  shiftReading (-Displacement.step j)
    (incr (Displacement.step j) (incr (Displacement.step j) X))

theorem defect_eq (j : Fin 3) (u : ℝ) (w : ℕ) (X : Probe) :
    defect j u w X =
      u⁻¹ • remainder (jump j w) X + ((w:ℝ)/u/2) • shiftedSecond j X := by
  have he : shiftedSecond j X = incr (Displacement.step j) X -
      shiftReading (-Displacement.step j) (incr (Displacement.step j) X) := by
    unfold shiftedSecond
    rw [incr,shift_sub,shift_shift,neg_add_cancel,shift_zero]
  rw [defect,central_eq,remainder,linear,he,← show
    incr (jump j w) X = shiftReading (jump j w) X - X from rfl]
  simp only [div_eq_mul_inv]
  module

theorem local_defect (hX : InBox (freeState betaChi) w X) (hw : 0 < w)
    (hh : 8*w ≤ h) (j : Fin 3) (u : ℝ) :
    InBox (freeState betaChi) h (defect j u w X) := by
  have ha : InBox (freeState betaChi) (w+w) (incr (jump j w) X) := (hX.move free_at_chi (jump_mem j w)).sub (hX.enlarge (Nat.le_add_right w w))
  exact ((ha.enlarge (by omega : w+w ≤ h)).smul _).sub
    (((hX.central free_at_chi j).enlarge (by omega : w+1 ≤ h)).smul _)

private theorem two (hu : 0 < u) (hw : 0 < w) (hh : 8*w ≤ h) {M : ℝ} (hM : 0 ≤ M) :
    u⁻¹ * (Displacement.cost * ((w:ℝ)/h)^2 * M) + ((w:ℝ)/u/2) * ((Displacement.rate/h)^2 * M) ≤
      (2*Displacement.cost)*((w:ℝ)/h)^2 / u * M := by
  have hh' : 0 < (h:ℝ) := Nat.cast_pos.mpr (by omega)
  have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have hv : Displacement.rate^2 ≤ 2*Displacement.cost*(w:ℝ) := by
    unfold Displacement.cost
    nlinarith [mul_le_mul_of_nonneg_right hw' (sq_nonneg Displacement.rate)]
  have hv' := mul_le_mul_of_nonneg_right hv hM
  field_simp
  linarith only [hv']

theorem bound (hX : InBox (freeState betaChi) w X) (hu : 0 < u) (hw : 0 < w)
    (hh : 8*w ≤ h) (j : Fin 3) :
    mirror (freeState betaChi) (defect j u w X) h ≤
      2*Displacement.cost*((w:ℝ)/h)^2 / u * mirror (freeState betaChi) X (h/2) := by
  have hr := hX.remainder free_at_chi hw (jump_mem j w)
  have hs := ((hX.difference free_at_chi j).difference free_at_chi j).move
    free_at_chi (negative_mem j)
  have hn : -Displacement.step j ∈ box w :=
    Critical.Cut.box_subset hw (negative_mem j)
  rw [defect_eq]
  refine (add_le free_at_chi ((hr.enlarge (by omega : w+w ≤ h)).smul _)
    ((hs.enlarge (by omega : w+1+1+1 ≤ h)).smul _)).trans ?_
  rw [mirror_smul,mirror_smul,abs_of_pos (by positivity : 0 < u⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ (w:ℝ)/u/2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (error_le free_at_chi hX hw hh (jump_mem j w)) (by positivity))
    (mul_le_mul_of_nonneg_left (second free_at_chi hX hw hh hn j j) (by positivity))).trans ?_
  exact two hu hw hh (mirror_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap
end
