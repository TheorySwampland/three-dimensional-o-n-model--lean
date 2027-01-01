module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Visit.Setup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The outer radius and the test ball remain well inside the usable logarithmic range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Peak Peak.Curvature
open Rigid.Special.WallFilter (Polar Reading)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {D d P : ℝ} {z : Sample}


open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)

variable {g : Primitive.Control} {M a q t B L C : ℝ}
    {F : Frame} {H : Shell F.ν D g}


variable {μ e : ℝ}

structure Widths (w : Window) (g : Primitive.Control) (μ e d M : ℝ) : Prop where
  ratio : w.u ≤ μ*w.a
  thin : w.a ≤ 1
  extra : w.u ≤ e*w.a
  tiny : w.u ≤ e
  field : exp (50*d) ≤ w.f
  edge : w.f ≤ w.L
  domain : d ∈ Icc 0 (e*M)
  outer : w.L ≤ exp (e*M)
  window : 4*w.L ≤ exp (g.c*M/4)

theorem widths (h : Setup r g μ e) (w : Late r M B e) :
    Widths (shifted r M B) g μ e (r.b_f*M/100) (M/2) := by
  have hb := w.positive
  obtain ⟨hl,hu⟩ := abs_le.mp w.shift
  obtain ⟨h₀,h₁,h₂,h₃⟩ := Late.logs h w
  have hf := mul_le_mul_of_nonneg_right h.far w.size
  have ho := mul_le_mul_of_nonneg_right h.outer w.size
  have hi := h.edge
  have hh (x : ℝ) (hx : 1 ≤ x*r.C) :
      exp (-r.b₂*M)/B ≤ x * (r.C*exp (-r.b₂*M)/B) := by
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (exp_pos _).le hx) hb.le
  have hv (x : ℝ) : exp x / B = exp (x-log B) := by rw [exp_sub,exp_log hb]
  refine ⟨hh μ h.aperture,?_,hh e h.side,?_,?_,?_,⟨by positivity,?_⟩,?_,?_⟩
  · change r.C*exp (-r.b₂*M)/B ≤ 1
    rw [div_le_one hb]
    conv_lhs => arg 1; rw [← exp_log hi]
    rw [← exp_add,← le_log_iff_exp_le hb]
    linarith only [w.threshold,hl,h₀,h₁]
  · change exp (-r.b₂*M)/B ≤ _
    rw [hv]
    exact (exp_le_exp.mpr (by linarith only [h₁,h₀,hl])).trans w.inner
  · change _ ≤ exp (r.b_f*M)/B
    rw [hv,exp_le_exp]
    linarith only [hu,h₀]
  · exact div_le_div_of_nonneg_right (exp_le_exp.mpr h₃) hb.le
  · linarith only [hf,h₀,h₃]
  · change exp (r.b₄*M)/B ≤ _
    rw [hv,exp_le_exp]
    linarith only [hf,h₃,hl,h₀]
  change 4*(exp (r.b₄*M)/B) ≤ _
  rw [hv]
  refine (mul_le_mul_of_nonneg_right w.band (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [ho,hl,h₃,h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
