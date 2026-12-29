module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Norm

/-! The insertion and its reference are controlled by the classical ring.
The two label masks in the sandwich act diagonally on the full finite region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Matrix
open scoped Matrix.Norms.L2Operator

variable {X U I : Type} [DecidableEq U]

def controlledReference (m : U → X → ℝ) : Matrix (X × U) (X × U) ℂ :=
  controlled fun u => (Clamp.reference (m u)).map Complex.ofReal

variable [Fintype X]

def controlledClamp [Fintype I] [DecidableEq I] (m : U → X → ℝ) (a : X × U → I)
    (r : ℝ) : Matrix (X × U) (X × U) ℂ :=
  controlled fun u => (Clamp.clamp (m u) (fun x => a (x,u)) r).map Complex.ofReal

omit [DecidableEq U] in
def clampCoefficient [DecidableEq I] (m : U → X → ℝ) (a : X × U → I)
    (r : ℝ) (T : U → Matrix X X ℂ) (u : U) (i j : I) : ℂ :=
  let W := (Clamp.wave (m u) (fun x => a (x,u))).map Complex.ofReal
  let g := Wᵀ * T u * W
  g i j / ((Clamp.mass (m u) (fun x => a (x,u)) i + r : ℝ) : ℂ) /
    ((Clamp.mass (m u) (fun x => a (x,u)) j + r : ℝ) : ℂ)

omit [DecidableEq U] in
private theorem reference_norm_le_one [DecidableEq X] {m : X → ℝ} (hm : ∀ x, 0 ≤ m x)
    (hs : ∑ x, m x ≤ 1) : ‖Clamp.reference m‖ ≤ 1 := by
  let W : Matrix X Unit ℝ := Matrix.of (fun x _ => Real.sqrt (m x))
  have href : Clamp.reference m = W * Wᵀ := by
    ext x y
    simp [W,Clamp.reference,Matrix.mul_apply]
  have hgram : Wᵀ * W = diagonal (fun _ : Unit => ∑ x, m x) := by
    ext i j
    cases i
    cases j
    simp [W,Matrix.mul_apply,Real.mul_self_sqrt (hm _)]
  have hW : ‖W‖ * ‖W‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self,conjTranspose_eq_transpose_of_trivial,
      hgram,l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => ?_
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => hm x)]
  rw [href]
  refine (l2_opNorm_mul W Wᵀ).trans ?_
  rwa [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]

variable [Fintype U] [DecidableEq X]

theorem controlledReference_norm_le_one {m : U → X → ℝ}
    (hm : ∀ u x, 0 ≤ m u x) (hs : ∀ u, ∑ x, m u x ≤ 1) :
    ‖controlledReference m‖ ≤ 1 :=
  controlled_norm_le _ zero_le_one fun u =>
    (Loop.Time.Light.Wave.norm_complex_le _).trans (reference_norm_le_one (hm u) (hs u))

variable [Fintype I] [DecidableEq I]

theorem controlledClamp_norm_le_one {m : U → X → ℝ} (hm : ∀ u x, 0 ≤ m u x)
    (a : X × U → I) {r : ℝ} (hr : 0 < r) : ‖controlledClamp m a r‖ ≤ 1 :=
  controlled_norm_le _ zero_le_one fun u =>
    Clamp.norm_complex_clamp_le_one (hm u) hr (fun x => a (x,u))

theorem controlled_sandwich (m : U → X → ℝ) (a : X × U → I)
    (r : ℝ) (T : U → Matrix X X ℂ) :
    controlledClamp m a r * controlled T * controlledClamp m a r =
      ∑ i, ∑ j,
        diagonal (fun p : X × U => clampCoefficient m a r T p.2 i j *
          (if a p = i then 1 else 0)) *
        controlledReference m * diagonal (fun p : X × U => if a p = j then 1 else 0) := by
  let P (u : U) := (Clamp.clamp (m u) (fun x => a (x,u)) r).map Complex.ofReal
  let R (u : U) := (Clamp.reference (m u)).map Complex.ofReal
  let d (i j : I) (u : U) (x : X) :=
    clampCoefficient m a r T u i j * (if a (x,u) = i then 1 else 0)
  let e (j : I) (u : U) (x : X) : ℂ := if a (x,u) = j then 1 else 0
  have hb (u : U) :
      P u * T u * P u = ∑ i, ∑ j, diagonal (d i j u) * R u * diagonal (e j u) := by
    change (Clamp.clamp (m u) _ r).map Complex.ofReal * T u *
      (Clamp.clamp (m u) _ r).map Complex.ofReal = _
    rw [Clamp.sandwich]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change clampCoefficient m a r T u i j •
      (Clamp.mask (fun x => a (x,u)) i * R u * Clamp.mask (fun x => a (x,u)) j) = _
    simp only [← smul_mul_assoc,Clamp.mask,← diagonal_smul,Pi.smul_def,smul_eq_mul,d,e]
  change controlled P * controlled T * controlled P = _
  rw [← controlled_mul,← controlled_mul]
  simp only [hb]
  rw [controlled_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [controlled_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [controlled_mul,controlled_diagonal,controlledReference,d,e,R]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
