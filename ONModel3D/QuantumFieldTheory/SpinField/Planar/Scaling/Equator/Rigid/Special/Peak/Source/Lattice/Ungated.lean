module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.RawGate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The auxiliary gate is identically one on the support of
the two cutoffs at all sufficiently late physical visits. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set Motion
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one)
open Critical
open scoped Topology

variable {s t n u : ℝ} {x y : Point 2}

theorem moving_one {a M : ℝ} (hs : 0 < s) (hu : u ∈ Icc (0:ℝ) 1)
    (hx : outer t s n x u ≠ 0) (ha : 0 < a) (hy : cut a y ≠ 1)
    (he : 8 * exp (-M) * (exp t * exp n)^2 ≤ s*a^2)
    (hf : 2 * exp (-M) * exp n ≤ 1) :
    movingGate s (exp (-M)) (lengthLog t s x u) y = 1 := by
  have hv := cap_bound hs hx
  have hb := (lt_of_not_ge fun h => hy (cut_one ha h)).le.trans (Collision.norm_le_radius y)
  have hd := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos (exp_pos t) (D_pos hs.le x)).le
      (mul_le_mul_of_nonneg_left hv (exp_pos _).le) 2)
    (show 0 ≤ 8*exp (-M) by positivity)
  have hq := (hd.trans he).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hb 2) hs.le)
  change 8 * exp (-M) * (exp t * D s x)^2 ≤ s * radius y^2 at hq
  have hm := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 2*exp (-M))).trans hf) (by positivity : 0 ≤ s*radius y^2)
  have hp := mul_le_mul_of_nonneg_left (length_product hs hu t x y) (exp_pos (-M)).le
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le,le_div_iff₀ (exp_pos _),le_div_iff₀ (by positivity)]
  linarith only [hm,hq,hp]

theorem raw_limit {ι : Type*} {l : Filter ι} {M τ σ : ι → ℝ}
    (ht : Tendsto τ l (𝓝 t)) (hs : Tendsto σ l (𝓝 s)) (hp : 0 < s)
    (hm : Tendsto M l atTop) {b₂ b b₄ b_f C b_x : ℝ}
    (hC : 0 < C) (hb : 0 < b₂) (hx : 2*b₂+2*b_x < 1) (b_h : ℝ) (F : ι → Frame) :
    ∀ᶠ i in l, let w := Window.shrink b₂ b b₄ b_f C (M i)
      raw (F i) w (M i) b_x b_h (τ i) (σ i) =
        ungated (F i) w (τ i) (σ i) (b_x*M i) (exp (-(b_h*M i))) := by
  have hh := tendsto_exp_neg_atTop_nhds_zero.comp (hm.const_mul_atTop
    (show 0 < 1-2*b₂-2*b_x by linarith only [hx]))
  have hh' := tendsto_exp_neg_atTop_nhds_zero.comp (hm.const_mul_atTop
    (show 0 < 1-b_x by linarith only [hx,hb]))
  have ha := ((ht.rexp.pow 2).const_mul 8).mul hh
  have hd := hs.mul_const (C^2)
  have he := hh'.const_mul 2
  rw [mul_zero] at ha he
  filter_upwards [(ha.eventually_lt hd (by positivity)).mono (fun _ hv => hv.le),he.eventually_le_const one_pos,
    hs.eventually_const_lt hp] with i hi hj hi'
  intro w
  refine raw_eq _ _ _ _ _ _ _ fun u hu x hx y _ hy => moving_one hi' hu hx
    (show 0 < w.a from mul_pos hC (exp_pos _)) hy ?_ ?_
  · change 8 * exp (τ i)^2 * exp (-((1-2*b₂-2*b_x)*M i)) ≤ σ i*C^2 at hi
    change _ ≤ σ i * (C * exp (-b₂*M i))^2
    refine le_trans ?_ (show 8 * exp (τ i)^2 * exp (-((1-2*b₂-2*b_x)*M i)) *
      exp (-b₂*M i)^2 ≤ _ from (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans_eq
        (by ring))
    have eq : exp (-M i) * exp (b_x*M i)^2 =
        exp (-((1-2*b₂-2*b_x)*M i)) * exp (-b₂*M i)^2 := by
      simp only [sq,← exp_add]
      congr 1
      ring
    rw [mul_pow]
    linarith only [congrArg (fun x => 8 * exp (τ i)^2 * x) eq]
  change 2 * exp (-((1-b_x)*M i)) ≤ 1 at hj
  rw [mul_assoc,← exp_add,show -M i + b_x*M i = -((1-b_x)*M i) by ring]
  exact hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
