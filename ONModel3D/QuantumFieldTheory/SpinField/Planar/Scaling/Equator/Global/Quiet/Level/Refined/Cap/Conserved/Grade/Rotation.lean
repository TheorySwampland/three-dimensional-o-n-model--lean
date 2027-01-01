module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Level
import Mathlib.Tactic.FinCases

/-! Rotations on the full energy space obey the same brackets as on a primary. In particular the Casimir is compatible with primary inclusion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l d : ℝ} {i j : Fin 3}
    {x y : Space G Δ} {a b : Fin 3} {n : ℕ} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

theorem second (h : i ≠ j) (h' : a ≠ b) (u : level G Δ p) (r : Fin n → Fin 2)
    (hz : Good z) :
    ⟪(generator hc hb p h (generator hc hb p h' u)).val,state G Δ r z⟫_ℝ =
      ⟪u.val, fderiv ℝ (fderiv ℝ (state G Δ r)) z (Stress.Insertion.Radial.angular z i j)
        (Stress.Insertion.Radial.angular z a b) +
        fderiv ℝ (state G Δ r) z
          (Stress.Insertion.Radial.angular (Stress.Insertion.Radial.angular z i j) a b)⟫_ℝ := by
  rw [test_state hc hb h _ r hz]
  let w := Stress.Insertion.Radial.angular z i j
  have h₁ := (hasDerivAt_const (0:ℝ) (generator hc hb p h' u).val).inner ℝ
    (through (state_deriv hc r hz).differentiableAt w)
  have h₂ := (hasDerivAt_const (0:ℝ) u.val).inner ℝ (angular_deriv hc r hz w a b)
  rw [inner_zero_left,add_zero] at h₁ h₂
  have ht : Tendsto (fun t : ℝ => z + t • w) (𝓝 0) (𝓝 z) := by
    simpa using (ray_deriv z w).continuousAt.tendsto
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually hz.eventually] with t hu
  exact test_state hc hb h' u r hu

theorem bracket (h : i ≠ j) (h' : a ≠ b) {k m : Fin 3} (h'' : k ≠ m)
    (he : ∀ {N : ℕ} (v : Config 2 N),
      Stress.Insertion.Radial.angular (Stress.Insertion.Radial.angular v i j) a b -
      Stress.Insertion.Radial.angular (Stress.Insertion.Radial.angular v a b) i j =
        Stress.Insertion.Radial.angular v k m)
    (u : level G Δ p) :
    generator hc hb p h (generator hc hb p h' u) -
      generator hc hb p h' (generator hc hb p h u) = generator hc hb p h'' u := by
  apply Subtype.ext
  apply inner_vector_ext
  intro w
  have hs := (state_smooth hc w.label w.good).isSymmSndFDerivAt (by simp)
  rw [Submodule.coe_sub,inner_sub_left,vector_eq_state,
    second hc hb h h' u w.label w.good,second hc hb h' h u w.label w.good,
    test_state hc hb h'' u w.label w.good,
    hs (Stress.Insertion.Radial.angular w.point i j) (Stress.Insertion.Radial.angular w.point a b),
    ← inner_sub_right,add_sub_add_left_eq_sub,← map_sub,he]
  rfl

def action (p : ℝ) : Angular (level G Δ p) where
  X := generator hc hb p (by decide : (0:Fin 3) ≠ 1)
  Y := generator hc hb p (by decide : (0:Fin 3) ≠ 2)
  Z := generator hc hb p (by decide : (1:Fin 3) ≠ 2)
  XY := bracket hc hb _ _ _ (by
    intro N v
    funext k t
    fin_cases t <;> norm_num [Stress.Insertion.Radial.angular,axis,Pi.single_apply])
  YZ := bracket hc hb _ _ _ (by
    intro N v
    funext k t
    fin_cases t <;> norm_num [Stress.Insertion.Radial.angular,axis,Pi.single_apply])
  ZX := bracket hc hb _ _ _ (by
    intro N v
    funext k t
    fin_cases t <;> norm_num [Stress.Insertion.Radial.angular,axis,Pi.single_apply])
  skewX := skew hc hb _
  skewY := skew hc hb _
  skewZ := skew hc hb _

theorem primary {u : Primary G Δ d} :
    (action hc hb d).C ⟨u.val,(mem.mpr u.property.1)⟩ =
      ⟨((angles hc hb d).C u).val,mem.mpr ((angles hc hb d).C u).property.1⟩ := by
  apply Subtype.ext
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade
end
