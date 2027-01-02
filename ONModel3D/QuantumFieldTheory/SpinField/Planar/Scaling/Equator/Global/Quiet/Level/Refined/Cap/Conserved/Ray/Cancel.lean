module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.PlaneTest
import Mathlib.Tactic.LinearCombination

/-! An odd Ward identity summing the two displaced legs forces the coefficient of the planar linear-radial profile to vanish. -/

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

theorem cancel {F G : Point 2 → ℂ} {s : ℝ} {r : Point 2} {c : ℂ}
    (hs : 0 < s) (ht : s < 2) (hr : r ≠ 0) (hp : coordinate r ≠ 0) (hk : Odd k)
    (hF : ContDiffAt ℝ ∞ F 0) (hG : ContDiffAt ℝ ∞ G 0)
    (hf : ∀ᶠ p in 𝓝 (0:Point 2), p 2 = 0 → F p = c * leaf s r p)
    (hg : ∀ᶠ p in 𝓝 (0:Point 2), p 2 = 0 → G p = -(c * leaf s r (-p)))
    (hz : jet (axis 0) (axis 1) k F 0 + jet (axis 0) (axis 1) k G 0 = 0) :
    c = 0 := by
  have hu := leaf_smooth s hr
  let f (p : Point 2) := c * leaf s r p
  have h : ContDiffAt ℝ ∞ f 0 := contDiffAt_const.mul hu
  have h' : ContDiffAt ℝ ∞ (fun p => f (-p)) 0 :=
    (show ContDiffAt ℝ ∞ f (-0) by rwa [neg_zero]).comp 0 contDiffAt_id.neg
  have h₁ := plane_jet hF h hf k
  have h₂ := plane_jet hG (show ContDiffAt ℝ ∞ (fun p => (-1:ℂ) * f (-p)) 0 from
    contDiffAt_const.mul h') (by simpa only [neg_one_mul] using hg) k
  have hn := (scale_change (axis (d:=2) 0) (axis 1) (-1)).linear k (h := f) (x := 0)
    (by rw [map_zero]; exact h)
  simp only [neg_one_smul,_root_.neg_apply,ContinuousLinearMap.id_apply,neg_zero,
    Complex.ofReal_neg,Complex.ofReal_one,hk.neg_one_pow,neg_one_mul] at hn
  rw [constant_mul _ _ _ _ h',hn,neg_one_mul,neg_neg] at h₂
  rw [h₁,h₂] at hz
  have hh : jet (axis 0) (axis 1) k f 0 = 0 := by linear_combination hz / 2
  unfold f at hh
  rw [constant_mul _ _ _ _ hu] at hh
  exact (mul_eq_zero.mp hh).resolve_right (leaf_ne hs ht hr hp hk.pos)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
