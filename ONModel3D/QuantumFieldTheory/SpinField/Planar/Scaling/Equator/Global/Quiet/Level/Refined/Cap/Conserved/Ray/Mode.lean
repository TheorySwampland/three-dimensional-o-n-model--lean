module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Angular
import Mathlib.Tactic.Ring

/-! The magnetic matrix element of a highest pair is a smooth homogeneous function on the entire open ball with the prescribed frequency. -/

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

open Stress.WardFlux (magneticState magneticState_smooth)
open Frequency (TopPair)
open Grade (level action)

def test (u v : Space G Δ) (m : Fin 2) (p : Point 2) : ℂ :=
  read u v (magneticState hc m p)

theorem test_smooth (u v : Space G Δ) (m : Fin 2) (hp : radius p < 1) :
    ContDiffAt ℝ ∞ (test hc u v m) p := by
  have hm := magneticState_smooth hc m hp
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_const.inner ℝ hm)).add
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (contDiffAt_const.inner ℝ hm)))

include hb

theorem scale_read (u : level G Δ (Δ+k)) (m : Fin 2) {t : ℝ} (ht : UnitRadius t)
    (hp : radius p < 1) :
    (⟪u.val,magneticState hc m (t • p)⟫:ℂ) = (t:ℂ)^k * ⟪u.val,magneticState hc m p⟫ := by
  have h := flow_symm hc hb ht u.val (magneticState hc m p)
  rw [(Grade.mem.mp u.property) t ht,scale_center hc hb m ht hp,real_inner_smul_left,
    real_inner_smul_right,Real.rpow_add ht.1,Real.rpow_natCast] at h
  norm_cast
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos ht.1 Δ).ne' (by rw [← mul_assoc,h])

theorem weight {u v : level G Δ (Δ+k)}
    (h : TopPair (action hc hb (Δ+k)) k u v) (m : Fin 2) :
    Weight k k (test hc u.val v.val m) := by
  refine ⟨fun hp => test_smooth hc _ _ m hp,?_,?_⟩
  · intro t ht x hx
    rw [test,test,read,read,scale_read hc hb u _ ht hx,scale_read hc hb v _ ht hx]
    ring
  intro t x hx
  rw [test,test,← rotate_center hc m t hx,rotate hc hb h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
