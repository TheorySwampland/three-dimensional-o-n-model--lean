module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Modes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Reserve

/-! The two signs are read from a fixed real insertion and its
reflected copy. Radius one half at both ends reserves a factor
four of the radial scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

open Neutral.Angular (step step_limit)

variable {E : Type} {p : ℝ}

open Neutral (MatrixElement ground derivative)
open Neutral.Angular (exponent)
open Neutral.Dipole (source)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℝ}
    (J : E →ₗᵢ[ℝ] Magnetic K Δ)

def front (d : ℝ) (i : Fin 3) := leg J d (pair i).1

def back (d : ℝ) (i : Fin 3) : Option E → Magnetic K Δ
  | none => Leg.flip K Δ i (pole K Δ (site (pair i).1))
  | some x => Leg.flip K Δ i (prepare K Δ d (pair i).1 (Leg.flip K Δ i (J x)))

def fixed (i : Fin 3) : Option E → Prop
  | none => True
  | some x => Leg.flip K Δ i (J x) = J x

theorem back_eq {w : Option E} (hw : fixed J i w) :
    back J d i w = Leg.flip K Δ i (front J d i w) := by
  cases w with
  | none => rfl
  | some x =>
    change Leg.flip K Δ i (J x) = J x at hw
    rw [back,hw]
    rfl

/-- At the first two unused times the same interior reading
at time two is retained. -/
def matrix (d : ℝ) (i : Fin 3) (k : ℕ) (b : Bool) : MatrixElement E :=
  fun v w => (1/4:ℝ)^Δ * ⟪front J d i v,flow (magneticExtension K) Δ (buffer (max k 2))
    (if b then front J d i w else back J d i w)⟫_ℝ

theorem normalization (k : ℕ) :
    Real.exp (k * Δ) * (1/4:ℝ)^Δ = (buffer k ^ Δ)⁻¹ := by
  rw [one_div,Real.inv_rpow (by norm_num),buffer,Real.mul_rpow (by norm_num) (step_unit k).1.le,
    step,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,neg_mul,Real.exp_neg,mul_inv,inv_inv]
  exact mul_comm _ _

theorem scaled {n : ℕ} (hn : 2 ≤ n) (b : Bool) (v w : Option E) :
    Real.exp (n*Δ) * matrix J d i n b v w =
      ⟪front J d i v,normalized (magneticExtension K) Δ Δ (buffer n)
        (if b then front J d i w else back J d i w)⟫_ℝ := by
  rw [matrix,max_eq_left hn,← mul_assoc,normalization,normalized,smul_apply,real_inner_smul_right]

theorem split (h : Geometry K Δ) {n : ℕ} (hn : 2 ≤ n) (ht : UnitRadius (buffer n))
    (v w : Option E) (hw : fixed J i w) :
    let Y := front J d i
    Real.exp (n*Δ) * matrix J d i n true v w =
      evenForm i Y n v w + buffer n * oddForm i Y n v w ∧
    Real.exp (n*Δ) * matrix J d i n false v w =
      evenForm i Y n v w - buffer n * oddForm i Y n v w := by
  have hh := h.separate ht i (front J d i v) (front J d i w)
  dsimp only at hh ⊢
  have hr : buffer n * ((buffer n)^(Δ+1))⁻¹ = ((buffer n)^Δ)⁻¹ := by
    rw [Real.rpow_add ht.1,Real.rpow_one,mul_inv,mul_left_comm,mul_inv_cancel₀ ht.1.ne',mul_one]
  rw [scaled J hn,scaled J hn,back_eq J hw]
  simp only [ite_true,Bool.false_eq_true,ite_false,evenForm,oddForm,form,normalized,smul_apply,
    real_inner_smul_right,hh.1,hh.2]
  rw [← mul_assoc (buffer n),hr,mul_add,mul_sub]
  exact ⟨rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
