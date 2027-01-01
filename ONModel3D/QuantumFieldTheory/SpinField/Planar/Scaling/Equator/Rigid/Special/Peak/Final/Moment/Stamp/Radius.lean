module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Room
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the working radius, both normalized chart logarithms
and the two apertures while keeping the lattice time unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}


open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

namespace Fine

variable (h : Fine r G μ e σ Λ)
include h

theorem high : 0 < r.b₄ := h.field.trans_le h.width

theorem slow_outer : 4*r.b₄ ≤ 1/100 := h.far.trans h.small

theorem stages (hm : 0 ≤ M) :
    0 ≤ margin r M ∧ 2*margin r M ≤ log (reach r M) ∧ 12*log (reach r M) ≤ M/2 ∧
      margin r M ≤ M/8 := by
  unfold reach margin
  rw [log_exp]
  have h₁ := mul_le_mul_of_nonneg_right h.width hm
  have h₂ := mul_le_mul_of_nonneg_right h.slow_outer hm
  have h₃ := mul_nonneg h.field.le hm
  refine ⟨by positivity,by linarith only [h₁,h₃],by linarith only [h₂,hm],
    by linarith only [h₁,h₂,hm]⟩

theorem sufficient (hm : 5 ≤ margin r M) : 0 ≤ M := by
  exact nonneg_of_mul_nonneg_right (by unfold margin at hm; linarith only [hm] :
    0 ≤ r.b_f*M) h.field

theorem wide (hm : 5 ≤ margin r M) :
    1+4*(band r M).L ≤ reach r M ∧ (reach r M)⁻¹ ≤ (band r M).a := by
  have hM := h.sufficient hm
  have hd : 5 ≤ r.b₄*M := by
    unfold margin at hm
    linarith only [hm,mul_le_mul_of_nonneg_right h.width hM]
  have hn := mul_nonneg h.high.le hM
  have hp := one_le_exp hn
  constructor
  · change 1+4*exp (r.b₄*M) ≤ exp (4*r.b₄*M)
    have h₁ : 5 ≤ exp (3*r.b₄*M) := (by linarith only [hd] : (5:ℝ) ≤ 3*r.b₄*M+1).trans
      (add_one_le_exp _)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos (r.b₄*M)).le
    rw [← exp_add,show 3*r.b₄*M+r.b₄*M = 4*r.b₄*M by ring] at h₂
    linarith only [h₂,hp]
  change (exp (4*r.b₄*M))⁻¹ ≤ r.C*exp (-r.b₂*M)
  rw [← exp_neg]
  exact (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right h.outside hM,hn] :
    -(4*r.b₄*M) ≤ -r.b₂*M)).trans (le_mul_of_one_le_left (exp_pos _).le h.cost)

theorem tends : Tendsto (reach r) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (mul_pos (by norm_num) h.high))

theorem margin_tends : Tendsto (margin r) atTop atTop :=
  (tendsto_id.const_mul_atTop h.field).atTop_div_const (by norm_num)

end Fine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
