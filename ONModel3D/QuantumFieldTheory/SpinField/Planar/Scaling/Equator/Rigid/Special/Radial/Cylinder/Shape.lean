module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Decay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A thermal-axis cylinder and the two disjoint slabs swept out by a change of height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder

open Filter Set MeasureTheory
open scoped Topology ContDiff

open QFTInfra.Foundation QFTInfra.CFT
open Planar.Stress (Tensor)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge density enlarge Decays)

structure Flat (T : Point 2 → Tensor) (V : Point 2 → Point 2) (O : Set (Point 2)) : Prop where
  continuous : ∀ y ∈ O, ContinuousAt T y
  zero : ∀ {ψ : Point 2 → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∀ y ∈ tsupport ψ, y ∈ O) → charge T V ψ = 0

def outside (s b₀ b₁ : ℝ) : Set (Point 2) :=
  {y | b₀ < ‖y‖ ∧ b₁ < dist y (s • QFTInfra.CFT.axis 2)}

def upper (s d : ℝ) : Set (Point 2) := {y | d/2 < y 2 - s ∧ y 2 - s < 2*d}

def lower (s d : ℝ) : Set (Point 2) := {y | d/2 < s - y 2 ∧ s - y 2 < 2*d}

def transverse (y : Point 2) : ℂ := ⟨y 1,y 0⟩

def point (t : ℝ) (z : ℂ) : Point 2 := ![z.im,z.re,t]

def panel (s q : ℝ) (f : ℝ → ℝ) (y : Point 2) := plateAt q (transverse y) * f (y 2 - s)

def χ (s q d : ℝ) : Point 2 → ℝ := panel s q (height d)

def swept (d t : ℝ) := rise d t - rise (3*d/4) t

variable {s q d : ℝ}

theorem transverse_smooth : ContDiff ℝ ∞ transverse :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).prodMk (contDiff_apply ℝ _ 0))

theorem transverse_le (y : Point 2) : ‖transverse y‖ ≤ 2*‖y‖ := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (norm_le_pi_norm y 1) (norm_le_pi_norm y 0))

theorem transverse_sub (s : ℝ) (y : Point 2) : transverse (y - s • QFTInfra.CFT.axis 2) = transverse y := by
  simp [transverse,QFTInfra.CFT.axis]

theorem offset_le (s : ℝ) (y : Point 2) : |y 2 - s| ≤ dist y (s • QFTInfra.CFT.axis 2) := by
  rw [dist_eq_norm]
  have he : (y - s • (QFTInfra.CFT.axis 2 : Point 2) : Point 2) 2 = y 2 - s := by
    change y 2 - s * ((QFTInfra.CFT.axis 2 : Point 2) 2) = _
    simp [QFTInfra.CFT.axis]
  rw [← he]
  exact norm_le_pi_norm (y - s • (QFTInfra.CFT.axis 2 : Point 2) : Point 2) (2 : Fin 3)

theorem norm_le (y : Point 2) : ‖y‖ ≤ max ‖transverse y‖ |y 2| := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr fun i => ?_
  fin_cases i
  · exact (Complex.abs_im_le_norm (transverse y)).trans (le_max_left _ _)
  · exact (Complex.abs_re_le_norm (transverse y)).trans (le_max_left _ _)
  · exact le_max_right _ _

theorem panel_smooth (s q : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (panel s q f) :=
  ((plateAt_smooth q).comp transverse_smooth).mul
    (hf.comp ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).sub contDiff_const))

theorem panel_compact (s : ℝ) (hq : 0 < q) {f : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t, a ≤ |t| → f t = 0) : HasCompactSupport (panel s q f) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 (max (5*q) (a+|s|))) fun y hy => ?_
  by_cases h : 5*q ≤ ‖transverse y‖
  · rw [panel,plateAt_zero hq h,zero_mul]
  rw [panel,hf _ ?_,mul_zero]
  by_contra! ht
  apply hy
  rw [mem_closedBall_zero_iff]
  exact (norm_le y).trans (max_le_max (not_le.mp h).le (by
    rw [show y 2 = y 2 - s + s by ring]
    exact (abs_add_le _ _).trans (add_le_add ht.le le_rfl)))

theorem smooth (s q : ℝ) (hd : 0 < d) : ContDiff ℝ ∞ (χ s q d) :=
  panel_smooth s q (height_smooth hd)

theorem compact (s : ℝ) (hq : 0 < q) (hd : 0 < d) : HasCompactSupport (χ s q d) :=
  panel_compact s hq (a := 9*d/8) fun _ => height_zero hd

theorem change_smooth (hd : 0 < d) : ContDiff ℝ ∞ (swept d) :=
  (rise_smooth hd).sub (rise_smooth (by positivity))

theorem change_active (hd : 0 < d) {t : ℝ} (ht : swept d t ≠ 0) :
    3*d/4 ≤ t ∧ t ≤ 9*d/8 := by
  have h : 0 < 3*d/4 := by positivity
  constructor
  · by_contra! h'
    exact ht (by rw [swept,rise_zero hd (by linarith),rise_zero h h'.le,sub_self])
  · by_contra! h'
    exact ht (by rw [swept,rise_one hd h'.le,rise_one h (by linarith),sub_self])

theorem change_zero (hd : 0 < d) {t : ℝ} (ht : 2*d ≤ |t|) : swept d t = 0 := by
  by_contra h
  obtain ⟨ha,hb⟩ := change_active hd h
  rw [abs_of_pos (by linarith : 0 < t)] at ht
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder
end
