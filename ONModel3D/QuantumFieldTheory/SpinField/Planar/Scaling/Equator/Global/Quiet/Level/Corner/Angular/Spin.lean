module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Angular.Map
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A family of rotations starting at the identity. The displacement
parameter is chosen so the first variation of polar angle at z is the
real part of v times the direction of z. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Angular

open Filter Metric Real Set
open scoped Topology ComplexConjugate

variable {a b α β c d r s t h B C K L ε : ℝ} {v z : ℂ}

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

def denom (v : ℂ) (h : ℝ) (z : ℂ) : ℂ := 1 - h*v*z/4

def spin (v : ℂ) (h : ℝ) (z : ℂ) : ℂ := (z+h*conj v) / denom v h z

theorem denom_zero (v z : ℂ) : denom v 0 z = 1 := by simp [denom]

theorem spin_zero (v z : ℂ) : spin v 0 z = z := by simp [spin,denom_zero]

theorem continuous_denom (v : ℂ) : Continuous (fun p : ℝ × ℂ => denom v p.1 p.2) := by
  unfold denom
  fun_prop

theorem continuousAt_spin (v z : ℂ) :
    ContinuousAt (fun p : ℝ × ℂ => spin v p.1 p.2) (0,z) := by
  unfold spin
  refine ContinuousAt.div (by fun_prop) (continuous_denom v).continuousAt ?_
  exact (denom_zero v z).trans_ne one_ne_zero

theorem spin_action {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} (hG : Rotations G ξ) (v : ℂ) (h : ℝ) :
    ∃ U : Motion H, U G.vacuum = G.vacuum ∧ (∀ T, U (ξ T) = ξ T) ∧
      ∀ A : Set ℂ, IsOpen A → Bornology.IsBounded A → Bornology.IsBounded (spin v h '' A) →
        (∀ z ∈ closure A, denom v h z ≠ 0) →
        conjugate U (planeNet G.net A) = planeNet G.net (spin v h '' A) := by
  let b := (h:ℂ)*conj v/2
  let s := (Real.sqrt (1+‖b‖^2))⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hw : ‖(s:ℂ)‖^2 + ‖(s:ℂ)*b‖^2 = 1 := by
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg hs.le,← mul_one_add]
    unfold s
    rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  have hd (z : ℂ) : -conj ((s:ℂ)*b)*z/2 + conj (s:ℂ) = s*denom v h z := by
    simp only [b,denom,map_mul,map_div₀,map_ofNat,Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  have he : rotateSphere s ((s:ℂ)*b) = spin v h := by
    funext z
    rw [rotateSphere,spin,hd,show 2*((s:ℂ)*z/2+(s:ℂ)*b) = (s:ℂ)*(z+h*conj v) by
      unfold b; ring,mul_div_mul_left _ _ hn]
  obtain ⟨U,hU,hξ,hA⟩ := hG s ((s:ℂ)*b) hw
  rw [he] at hA
  refine ⟨U,hU,hξ,fun A ho hb ht hz => hA A ho hb ht fun z h => ?_⟩
  rw [hd]
  exact mul_ne_zero hn (hz z h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Angular
