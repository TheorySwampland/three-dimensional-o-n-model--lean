module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Safety
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Translate the safety conditions for a trajectory to
the inequalities at a single late observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Rate

open Final.Boundary

variable {B J₀ K m n R h G C A ε L J κ M : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {δ d δ₀ δ₁ γ C₀ T : ℝ}

namespace Safety

variable (a : Safety L T J κ δ δ₀ δ₁ d) (hr : s.Room r d C₀)

include a hr

theorem order (hδ : δ ∈ Ioc (0:ℝ) 1) (hk : 1 ≤ κ)
    (hl : 1 ≤ L) (ht : 1 ≤ T) (hj : 1 ≤ J)
    (hγ : γ ≤ r.b_x) (hm : 0 ≤ M) (hn : 2 ≤ r.b_x*M) :
    Scale L T J M (δ*r.b₂/10^6*M) (r.b_f*M) (r.b_h*M) (κ*r.b_x*M)
      (r.b_x*M) (γ*M) := by
  have hkp := zero_le_one.trans hk
  have bound (A : ℝ) (ha : 1 ≤ A) (hc : 100*(A*κ)*d ≤ 1) :
      100*(A*(κ*r.b_x*M)) ≤ r.b_h*M := by
    have hp : 0 ≤ 100*(A*κ) := mul_nonneg (by norm_num)
      (mul_nonneg (zero_le_one.trans ha) hkp)
    have h := mul_le_mul_of_nonneg_left hr.annulus.2 hp
    rw [← mul_assoc _ d r.b_h] at h
    have hh := h.trans (mul_le_of_le_one_left hr.sensor.1.le hc)
    convert mul_le_mul_of_nonneg_right hh hm using 1
    ring
  have h₀ := mul_le_mul_of_nonneg_right hr.sensor.2 hm
  have h₁ := mul_le_mul_of_nonneg_right a.small (mul_nonneg hr.field.1.le hm)
  have h₂ := mul_le_mul_of_nonneg_right hr.field.2 hm
  have h₃ := mul_le_mul_of_nonneg_right a.ward_scale (mul_nonneg hr.inner.1.le hm)
  have h₄ : r.b₂ ≤ 1/100 := by
    have hd := a.small.trans (show (1:ℝ)/100 ≤ 1 by norm_num)
    exact (hr.inner.2.trans (mul_le_of_le_one_left hr.outer.1.le hd)).trans
      ((hr.outer.2.trans (mul_le_of_le_one_left hr.exponent.1.le hd)).trans
        (hr.exponent.2.trans a.small))
  have h₅ := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hr.inner.1.le hδ.2) hm
  refine ⟨hm,hn,mul_le_mul_of_nonneg_right hγ hm,
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.annulus.1.le hk) hm,?_,
    bound L hl a.optical,bound T ht a.source,bound J hj a.geometric,?_,?_,?_⟩
  · simpa only [one_mul] using bound 1 le_rfl (by simpa only [one_mul] using a.base)
  · linarith only [h₀,h₁]
  · linarith only [h₂,h₃,mul_nonneg hr.field.1.le hm]
  · linarith only [h₅,mul_le_mul_of_nonneg_right h₄ hm]

end Safety

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
