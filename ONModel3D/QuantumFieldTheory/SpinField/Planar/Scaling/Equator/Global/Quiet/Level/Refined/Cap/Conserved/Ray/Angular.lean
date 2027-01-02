module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Character
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Frequency.Peak
import Mathlib.Tactic.Ring

/-! A pair of real radial vectors has a definite angular frequency exactly when each complex matrix element has the corresponding finite rotation character. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {m i : Fin 2} {n : ℕ}
    {p : Point 2} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

open Frequency (TopPair)
open Grade (level action)
local notation "h₀" => (by decide : (0:Fin 3) ≠ 1)
local notation "A" => action hc hb d
local notation "R" => Stress.Insertion.Radial.turn G Δ 0 1

theorem matrix_deriv (u : level G Δ d) (w : Space G Δ) (t : ℝ) :
    HasDerivAt (fun s => ⟪u.val,R s w⟫) (⟪((A).X u).val,R t w⟫) t := by
  have hv := velocity_deriv hc hb (transverse_bound hc hb) h₀ (Grade.mem.mp u.property).band
  have hd := (turn_at hc h₀ hv (-t)).scomp t (hasDerivAt_id' t).neg
  have hh := hd.inner ℝ (hasDerivAt_const t w)
  rw [inner_zero_right,zero_add,neg_smul,one_smul,inner_neg_left,
    turn_adjoint hc h₀,neg_neg] at hh
  change HasDerivAt _ (⟪-angularVelocity G Δ 0 1 u.val,R t w⟫) t
  rw [inner_neg_left]
  refine hh.congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp only [Function.comp_apply,turn_adjoint hc h₀,neg_neg]

theorem read_deriv (u v : level G Δ d) (w : Space G Δ) (t : ℝ) :
    HasDerivAt (fun s => read u.val v.val (R s w))
      (read ((A).X u).val ((A).X v).val (R t w)) t :=
  (matrix_deriv hc hb u w t).ofReal_comp.fun_add
    ((matrix_deriv hc hb v w t).ofReal_comp.const_mul I)

variable {u v : level G Δ d}

theorem rotate (h : TopPair A k u v) (w : Space G Δ) (t : ℝ) :
    read u.val v.val (R t w) = phase t ^ k * read u.val v.val w := by
  have hd (s) : HasDerivAt (fun r => read u.val v.val (R r w))
      (-(k:ℂ) * I * read u.val v.val (R s w)) s := by
    refine (read_deriv hc hb u v w s).congr_deriv ?_
    rw [h.left,h.right,Submodule.coe_smul,Submodule.coe_neg,Submodule.coe_smul]
    apply Complex.ext <;> simp [read,real_inner_smul_left]
  simpa only [turn_zero hc h₀] using character k hd t

theorem angular_of_rotate
    (h : ∀ w : Space G Δ, ∀ t, read u.val v.val (R t w) = phase t ^ k * read u.val v.val w) :
    TopPair A k u v := by
  have he (w : Space G Δ) : read ((A).X u).val ((A).X v).val w =
      -(k:ℂ) * I * read u.val v.val w := by
    have hm := (read_deriv hc hb u v w 0).unique
      (((character_deriv k 0).mul_const (read u.val v.val w)).congr_of_eventuallyEq
        (.of_forall (h w)))
    simpa only [turn_zero hc h₀,phase_zero,one_pow,mul_one] using hm
  constructor
  · apply Subtype.ext
    apply inner_vector_ext
    intro a
    simpa [read,real_inner_smul_left] using congrArg Complex.re (he (vector G Δ a))
  apply Subtype.ext
  apply inner_vector_ext
  intro a
  simpa [read,real_inner_smul_left] using congrArg Complex.im (he (vector G Δ a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
