module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Gate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the support of the physical angular window, removing the
chord gate commutes with all test substitutions. Consequently it
also commutes with differentiation of the weighted reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

open Equator.Quiet.Profile.Insertion (Frame)
open scoped BoundedContinuousFunction ContDiff

variable {P T : Tile} {B D A E : ℝ} {p : Point 2} {X Y : Tile.Family}
    {F : Frame} {w : Source.Lattice.Window} {W Z : Point 2 → ℝ}

open Raw.Radial (Data)
open Equator.Quiet.Profile.Insertion (cut)
open Critical NonGaussian Stress.Fixed

def Unmasked (d : Data) :=
  ∀ u ∈ Icc (0:ℝ) 1, ∀ y : Point 2, Angular.window d.s d.n y ≠ 0 →
    ∀ z : Site, cut d.w.a (d.F.position z) ≠ 1 → gateAt d.F d.t d.s u d.ε y z = 1

theorem gate_eventually {b₂ b_x γ C : ℝ} (hC : 0 < C) (hb : 0 < b₂) (hγ : 0 < γ)
    (hd : 2*b₂+2*b_x+γ < 1) :
    ∀ᶠ M : ℝ in atTop, ∀ F : Frame, ∀ b b₄ b_f b_h t s : ℝ, t ≤ 1 →
    exp (-(γ*M)) ≤ s →
    Unmasked ⟨F,Source.Lattice.Window.shrink b₂ b b₄ b_f C M,t,s,b_x*M,
      exp (-(b_h*M)),exp (-M)⟩ := by
  have h₁ := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop
      (show 0 < 1-2*b₂-2*b_x-γ by linarith only [hd]))).const_mul (8*exp 1^2)
  have h₂ := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop
      (show 0 < 1-b_x by linarith only [hd,hb,hγ]))).const_mul 2
  rw [mul_zero] at h₁ h₂
  filter_upwards [h₁.eventually_le_const (pow_pos hC 2),h₂.eventually_le_const one_pos]
    with M hm hh F b b₄ b_f b_h t s ht hs u hu y hy z hz
  have hp := (exp_pos _).trans_le hs
  have hj := J_pos hp.le y hu.1
  have hf : probeFactor t s y u ≠ 0 := by
    rw [probeFactor_eq]
    exact pow_ne_zero _ (inv_ne_zero (breadth_pos _ hp _ hu.1).ne')
  have he : Source.Lattice.outer t s (b_x*M) y u ≠ 0 :=
    mul_ne_zero hy (mul_ne_zero (mul_ne_zero (exp_pos _).ne' (pow_ne_zero _ hj.ne')) hf)
  refine Source.Lattice.moving_one hp hu he
    (show 0 < C*exp (-b₂*M) from mul_pos hC (exp_pos _)) hz ?_ ?_
  · change 8 * exp 1 ^ 2 * exp (-((1-2*b₂-2*b_x-γ)*M)) ≤ C^2 at hm
    change 8 * exp (-M) * (exp t * exp (b_x*M))^2 ≤ s * (C*exp (-b₂*M))^2
    rw [mul_pow,mul_pow]
    have h₃ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (exp_pos t).le (exp_le_exp.mpr ht) 2)
      (show 0 ≤ 8*exp (-M)*exp (b_x*M)^2 by positivity)
    have hi : exp (-M)*exp (b_x*M)^2 =
        exp (-((1-2*b₂-2*b_x-γ)*M))*exp (-(γ*M))*exp (-b₂*M)^2 := by
      simp only [sq,← exp_add]
      congr 1
      ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ C^2*exp (-b₂*M)^2))
    linarith only [h₃,congrArg (fun z => 8*exp 1^2*z) hi,
      mul_le_mul_of_nonneg_right hm (show 0 ≤ exp (-(γ*M))*exp (-b₂*M)^2 by positivity)]
  change 2 * exp (-((1-b_x)*M)) ≤ 1 at hh
  rw [mul_assoc,← exp_add,show -M + b_x*M = -((1-b_x)*M) by ring]
  exact hh

def Plain (P : Tile) (F : Frame) (w : Source.Lattice.Window) (ε : ℝ) (W : Point 2 → ℝ) :=
  ∀ y, W (P.source y) ≠ 0 → ∀ z : Site,
    cut w.a (F.position z) ≠ 1 → gateAt F P.t P.s P.u ε (P.source y) z = 1

def read (P : Tile) (F : Frame) (w : Source.Lattice.Window) (i : Fin 3)
    (g : Point 2 → ℝ) (v : Point 2) :=
  Final.Moment.read F w (lengthLog P.t P.s (P.source v) P.u) g i

theorem plain (r : P.Reader F w ε W X) (h : Plain P F w ε W) (i : Fin 3)
    (g : Point 2 →ᵇ ℝ) (v : Point 2) :
    X i v g = P.amplitude W i v * read P F w i g v := by
  rw [r.value]
  by_cases hv : W (P.source v) = 0
  · simp [Tile.amplitude,hv]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun z _ => ?_)
  by_cases hz : cut w.a (F.position z) = 1
  · simp [Source.Insertion.coefficient,hz]
  rw [h _ hv z hz,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
