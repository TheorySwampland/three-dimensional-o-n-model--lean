module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Payment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rates for the spatial comparison are chosen after
the two single-hole exponents. The remaining choices can be
made in a punctured right neighbourhood of zero curvature rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r₀ v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
variable {B G : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {γ C₀ L M T : ℝ}
open Peak (Sample)
open Peak.Exchange (band band_mono)

variable {d e q θ C₁ : ℝ}

structure Order (r : Rates) (d L : ℝ) : Prop where
  positive : 0 < r.b_x
  sensor : 0 < r.b_h
  hole : 0 < r.b₂
  wide : 5*r.b_x ≤ r.b₄
  allowed : 4*r.b_x ≤ d*r.b_f
  payment : L*(4*r.b_x)+18*r.b_x ≤ r.b_h/4

theorem order (hd : d ∈ Ioc (0:ℝ) 1) (hl : 1 ≤ L) :
    ∃ e ∈ Ioc (0:ℝ) 1, e ≤ d ∧ ∀ r : Rates, ∀ C₀ : ℝ,
      o.Room r e C₀ → Order r d L := by
  have hp : 0 < 16*L+72 := by linarith only [hl]
  let e := min (d/8) ((16*L+72)⁻¹)
  have he : e ≤ d/8 := min_le_left ..
  have he' : e ≤ 1 := by linarith only [he,hd.2]
  refine ⟨e,⟨lt_min (div_pos hd.1 (by norm_num)) (inv_pos.mpr hp),he'⟩,
    by linarith only [he,hd.1],fun r C₀ hr => ?_⟩
  have h₁ := hr.sensor.2.trans (mul_le_of_le_one_left hr.field.1.le he')
  have h₂ := hr.field.2.trans (mul_le_of_le_one_left hr.inner.1.le he')
  have h₃ := hr.inner.2.trans (mul_le_of_le_one_left hr.outer.1.le he')
  have h₄ := hr.annulus.2.trans (mul_le_mul_of_nonneg_right he hr.sensor.1.le)
  have h₅ := (mul_le_mul_of_nonneg_left hr.annulus.2 hp.le).trans
    (show (16*L+72)*(e*r.b_h) ≤ r.b_h by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left hr.sensor.1.le
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le).trans_eq (mul_inv_cancel₀ hp.ne')))
  have h₆ := mul_le_mul_of_nonneg_right hd.2 hr.sensor.1.le
  exact ⟨hr.annulus.1,hr.sensor.1,hr.inner.1,
    by linarith only [h₄,h₆,h₁,h₂,h₃,hr.sensor.1],
    by linarith only [h₄,mul_le_mul_of_nonneg_left h₁ hd.1.le,mul_pos hd.1 hr.sensor.1],
    by linarith only [h₅]⟩

theorem power (hx : 0 < r.b_x) (hh : 0 < r.b₂) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ M ≥ (0:ℝ),
      (exp (-r.b₂*M))^(-τ) ≤ exp (r.b_x*M/100) := by
  let τ := min 1 (r.b_x/(100*r.b₂))
  have ht : τ*(100*r.b₂) ≤ r.b_x :=
    (le_div_iff₀ (by positivity : 0 < 100*r.b₂)).mp (min_le_right ..)
  refine ⟨τ,⟨lt_min one_pos (by positivity),min_le_left ..⟩,fun M hm => ?_⟩
  rw [← exp_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ht hm]

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
