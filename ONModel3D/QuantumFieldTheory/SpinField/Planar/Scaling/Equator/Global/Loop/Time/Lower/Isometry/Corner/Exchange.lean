module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Exchange.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Corner.Carried
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Sample.Displaced
import Mathlib.Tactic.FinCases

/-! The axis exchange preserves displaced plane samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open MeasureTheory
open NonGaussian (betaChi)
open Light.Plane (Whole step)
open Light.Frequency (displacedSample)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

local notation "J" => Symmetry.Flip.swap.unitary hν

private theorem swap_along (i j : ℕ) : Symmetry.Flip.swap.lattice (along i j) = along j i := by
  funext k
  fin_cases k
  · change along i j 0 = along j i 0
    simp
  · change along i j 2 = along j i 1
    simp
  · change along i j 1 = along j i 2
    simp

private theorem swap_neg (v : Site) :
    Symmetry.Flip.swap.lattice (-v) = -Symmetry.Flip.swap.lattice v := by
  funext k
  fin_cases k <;> rfl

theorem carried_flip (P : Whole ν →L[ℂ] Whole ν) (i j : ℕ) :
    flip hν (carried hν P i j) = carried hν (flip hν P) j i := by
  simp only [carried,flip_mul,spatial_flip,swap_neg,swap_along]

private theorem step_pow_unitary (n : ℕ) (x : Whole ν) :
    (step hν ^ n) (J x) = J ((step hν ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ',mul_apply_eq_comp,ih,Symmetry.Flip.commute]

theorem sample_flip (P Q : Whole ν →L[ℂ] Whole ν) (x y : Whole ν)
    (N i j : ℕ) (l : ℤ) :
    displacedSample (step hν) (carried hν (flip hν P) j i) (flip hν Q) (J x) (J y) N l =
      displacedSample (step hν) (carried hν P i j) Q x y N l := by
  rw [← carried_flip]
  by_cases h : 0 ≤ l
  · simp only [displacedSample,ite_eq_left h,mul_apply_eq_comp,step_pow_unitary,
      flip_apply_unitary,LinearIsometryEquiv.inner_map_map]
  · simp only [displacedSample,ite_eq_right h,mul_apply_eq_comp,step_pow_unitary,
      flip_apply_unitary,LinearIsometryEquiv.inner_map_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
