module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Compare the displaced deposition cell to the rounded grid in the new unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Source.Motion (D D_pos)
open Source.Lattice (chartDecay chartDecay_pos Window)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {w : Window}
    {s t E B C R d h : ℝ} {x y c : Point 2}

variable {i k : Site}


structure Setup (F : Frame) (w : Window) (t R d : ℝ) : Prop where
  time : t ∈ Icc (0:ℝ) 1
  small : d ∈ Ioc (0:ℝ) (1/2)
  width : 1 ≤ d*w.f
  radius : 1 ≤ d*R
  smooth : 0 < F.ρ
  cell : 4*(F.ρ + exp (-F.t)) ≤ d

theorem Setup.window (h : Setup F w t R d) : 0 < w.f :=
  pos_of_mul_pos_right (zero_lt_one.trans_le h.width) h.small.1.le

theorem Setup.radius_pos (h : Setup F w t R d) : 0 < R :=
  pos_of_mul_pos_right (zero_lt_one.trans_le h.radius) h.small.1.le

def ratio (T : ℝ) := (Equator.Quiet.Profile.width T:ℝ) / exp T

def move (t : ℝ) (c x : Point 2) := exp (-t) • (x+c)

theorem Setup.ratio_mem (h : Setup F w t R d) :
    ratio (F.t+t) ∈ Icc 1 (1+d) := by
  refine ⟨(one_le_div (exp_pos _)).mpr (Nat.le_ceil _),?_⟩
  have hu : (Equator.Quiet.Profile.width (F.t+t):ℝ) ≤ exp (F.t+t)+1 :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le
  refine (div_le_div_of_nonneg_right hu (exp_pos _).le).trans ?_
  rw [add_div,div_self (exp_pos _).ne',one_div,← exp_neg]
  have he : exp (-(F.t+t)) ≤ exp (-F.t) := exp_le_exp.mpr (by linarith only [h.time.1])
  linarith only [h.cell,he,h.smooth,exp_pos (-F.t)]

theorem position (F : Frame) (t : ℝ) (k : Site) :
    exp (-t) • F.position k = ratio (F.t+t) • Grid.loc (F.t+t) k := by
  have hn : (0:ℝ) < Equator.Quiet.Profile.width (F.t+t) := Nat.cast_pos.mpr (width_pos _)
  funext i
  rw [Grid.loc,samplePoint_inverseMesh,Stress.Fixed.Construction.Response.mesh_val (width_pos _)]
  simp only [ratio,Frame.position,Count.dilation,Pi.smul_apply,smul_eq_mul,exp_add,exp_neg]
  field_simp

theorem Setup.near (h : Setup F w t R d) (hx : ‖move t c x‖ ≤ d/2)
    (hi : dist (F.position i) x ≤ F.ρ + exp (-F.t))
    (hy : dist (F.position (i+k)) y ≤ F.ρ + exp (-F.t)) :
    ‖move t c y - Grid.loc (F.t+t) k‖ ≤ d*(1+‖Grid.loc (F.t+t) k‖) := by
  let p := Grid.loc (F.t+t) k
  let r := ratio (F.t+t)
  have ht : exp (-t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr h.time.1)
  have ha : ‖move t c y - r • p - move t c x‖ ≤ d/2 := by
    have he : move t c y - r • p - move t c x =
        exp (-t) • ((y - F.position (i+k)) + (F.position i-x)) := by
      rw [show r • p = _ from (position F t k).symm,F.position_add,move,move,
        ← smul_sub,← smul_sub]
      congr 1
      abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht).trans ((norm_add_le ..).trans ?_)
    rw [← dist_eq_norm,← dist_eq_norm,dist_comm y]
    linarith only [hi,hy,h.cell]
  have hb := (norm_le_norm_add_norm_sub (move t c x) (move t c y - r • p))
  rw [norm_sub_rev (move t c x)] at hb
  have hc : ‖r • p - p‖ ≤ d*‖p‖ := by
    rw [show r • p - p = (r-1) • p by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.ratio_mem.1)]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.ratio_mem.2]) (norm_nonneg _)
  have hu := norm_sub_le_norm_sub_add_norm_sub (move t c y) (r • p) p
  change ‖move t c y - p‖ ≤ d*(1+‖p‖)
  linarith only [hu,ha,hb,hx,hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot
end
