module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Visit.Primary
import Mathlib.Tactic.Linarith

/-! A scale separated from the logarithmic endpoints keeps both apertures inside the prediction window. -/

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


def middle (r : Rates) (M B : ℝ) := exp (-r.b*M+log B/2)

def small (r : Rates) (M B : ℝ) := exp (-r.b*M-log B/2)

theorem middle_sq {B : ℝ} (hb : 0 < B) (r : Rates) (M : ℝ) :
    B * hole r M = middle r M B ^ 2 := by
  rw [middle,hole,← exp_log hb,sq]
  rw [log_exp,← exp_add,← exp_add]
  congr 1
  ring

theorem middle_div {B : ℝ} (hb : 0 < B) (r : Rates) (M : ℝ) :
    middle r M B/B = small r M B := by
  rw [middle,small,div_eq_iff hb.ne']
  conv_rhs => arg 2; rw [← exp_log hb]
  rw [← exp_add]
  congr 1
  ring

structure Sizes (g : Equator.Quiet.Profile.Primitive.Control) (r : Rates)
    (M a q P t B : ℝ) : Prop where
  unit : 0 < B
  scale : 64*r.b ≤ g.c
  depth : M ≤ t
  nonneg : 0 ≤ M
  positive : 0 < r.b
  large : 10 ≤ r.b*M
  bound : |log B| ≤ r.b*M/100
  amplitude : exp (-(g.c/16*M)) ≤ a
  power : q ∈ Icc 0 P
  slow : q ≤ 1

namespace Sizes

variable {g : Equator.Quiet.Profile.Primitive.Control}
    {M a q t B : ℝ} (h : Sizes g r M a q P t B)
include h

theorem geometry :
    64*(r.b*M) ≤ g.c*M ∧ 32*(g.c*M) ≤ M ∧
    -(r.b*M)/100 ≤ log B ∧ log B ≤ r.b*M/100 := by
  obtain ⟨hu,hv⟩ := abs_le.mp h.bound
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right h.scale h.nonneg],
    by linarith only [mul_le_mul_of_nonneg_right g.small h.nonneg],
    by linarith only [hu],hv⟩

theorem time : M/2 ≤ t + log B ∧ t + log B + g.c*(M/2) ≤ t+M := by
  obtain ⟨hp,ht,hl,hu⟩ := h.geometry
  constructor <;> linarith only [hp,ht,hl,hu,h.depth,h.large]

theorem integer : 128 ≤ middle r M B * exp t := by
  obtain ⟨hp,ht,hl,_⟩ := h.geometry
  rw [middle,← exp_add]
  exact (show (128:ℝ) ≤ 1+(-r.b*M+log B/2+t) by
    linarith only [hp,ht,hl,h.depth,h.large]).trans
      (by rw [add_comm]; exact add_one_le_exp _)

theorem small_range : small r M B ∈ Icc (exp (-(g.c*(M/2)/16))) (1/8) := by
  obtain ⟨hp,_,hl,hu⟩ := h.geometry
  rw [small]
  constructor
  · exact exp_le_exp.mpr (by linarith only [hu,hp,h.large])
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8),mul_comm,← le_div_iff₀ (exp_pos _),
    one_div,← exp_neg]
  exact le_trans (by linarith only [hl,h.large] :
    8 ≤ -(-r.b*M-log B/2)+1) (add_one_le_exp _)

theorem error : exp (-(g.c*(M/2))) ≤ middle r M B/B/64 := by
  rw [middle_div h.unit,small,le_div_iff₀' (by norm_num : (0:ℝ) < 64),
    ← le_div_iff₀ (exp_pos _),← exp_sub]
  obtain ⟨hp,_,_,hu⟩ := h.geometry
  exact le_trans (by linarith only [hp,h.large,hu] :
    64 ≤ -r.b*M-log B/2 - -(g.c*(M/2)) + 1) (add_one_le_exp _)

theorem margin (F : Frame) (ht : F.t = t) :
    Unit.Margin F g M a q P (hole r M) (middle r M B) B := by
  obtain ⟨ha,hb,hl,hu⟩ := h.geometry
  refine ⟨by linarith only [ha,h.bound,h.large],h.unit,?_,?_,?_,
    by rw [ht]; exact (div_nonneg h.nonneg zero_le_two).trans h.time.1,?_,?_,?_,?_,?_,
    h.error,h.power,h.slow⟩
  · rw [hole,← Real.le_log_iff_exp_le h.unit]
    linarith only [hl,h.large]
  · rw [hole,middle,exp_le_exp]
    linarith only [hl,h.large]
  · rw [middle,exp_le_one_iff]
    linarith only [hu,h.large]
  · rw [middle_div h.unit]
    exact (exp_le_exp.mpr (by linarith only [ha,h.large])).trans h.small_range.1
  · exact (exp_le_exp.mpr (by linarith only)).trans h.amplitude
  · rw [ht]
    exact h.integer
  · rw [middle_div h.unit]
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 8)).mp h.small_range.2
  rw [← middle_sq h.unit]
  exact mul_le_mul_of_nonneg_left (by
    rw [hole,sq,← exp_add,exp_le_exp]
    linarith only [h.large]) h.unit.le

end Sizes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
