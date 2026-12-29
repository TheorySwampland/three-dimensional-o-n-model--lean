module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Tip.Chart.Radius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed chord for two tangent signed circles. Units are chosen
so that their common normal has half-angle tangent q. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart

variable {p t : ℝ} {j : End}

def den (p t : ℝ) := pole p + 1/100 - t
def q (p t : ℝ) := p * ((1/100) / den p t)
def tilt (p : ℝ) := 2 * arctan p
def depth (p : ℝ) := 101/50 * p^2

theorem den_range (hp : Small p) (ht : t ∈ range p j) :
    den p t ∈ Icc (994/100000:ℝ) 1 := by
  unfold den
  cases j with
  | inner =>
    constructor <;> linarith only [(inner_mem ht).1,(inner_mem ht).2]
  | outer =>
    constructor <;> linarith only [(outer_mem ht).1,(outer_mem ht).2,
      hp.pole_mem.1,hp.pole_mem.2]

theorem q_range (hp : Small p) (ht : t ∈ range p j) :
    q p t ∈ Icc (p/100) (126/125*p) := by
  have hd := den_range hp ht
  have hd' : 0 < den p t := lt_of_lt_of_le (by norm_num) hd.1
  unfold q
  rw [← mul_div_assoc]
  constructor
  · rw [le_div_iff₀ hd']
    linarith only [mul_le_mul_of_nonneg_left hd.2 hp.pos.le]
  rw [div_le_iff₀ hd']
  linarith only [mul_le_mul_of_nonneg_left hd.1 hp.pos.le,hp.pos]

theorem sin_tilt (x : ℝ) : sin (tilt x) = 2*x/(1+x^2) := by
  rw [tilt,sin_two_mul,← tan_mul_cos (cos_arctan_pos x).ne',tan_arctan]
  rw [show 2*(x*cos (arctan x))*cos (arctan x) = 2*x*cos (arctan x)^2 by ring,
    cos_sq_arctan]
  ring

theorem cos_tilt (x : ℝ) : 1 - cos (tilt x) = 2*x^2/(1+x^2) := by
  rw [tilt,cos_two_mul',cos_sq_arctan,sin_sq_arctan]
  field_simp
  ring

private theorem signed (hp : Small p) (ht : t ∈ range p j) :
    other p t * (pole p-t) = (1+p^2) * (101/100*(pole p-t)+1/10000) := by
  rw [other,mul_assoc,add_mul (101/100:ℝ) _ (pole p-t),div_mul_cancel₀ _ (hp.away ht)]

private theorem junction (hp : Small p) (ht : t ∈ range p j) :
    (other p t-t)*(pole p-t) = (1+(q p t)^2)*(den p t)^2 := by
  have hd : 0 < den p t := lt_of_lt_of_le (by norm_num) (den_range hp ht).1
  rw [sub_mul,signed hp ht,q,← mul_div_assoc,div_pow,add_mul _ _ (den p t^2),div_mul_cancel₀ _ (sq_pos_of_pos hd).ne']
  unfold den pole
  ring

theorem horizontal (hp : Small p) (ht : t ∈ range p j) :
    (t-other p t)*sin (angle p t) + other p t * sin (tilt p) = 2*p := by
  have hd : 0 < den p t := lt_of_lt_of_le (by norm_num) (den_range hp ht).1
  have he : (other p t-t)*(pole p-t)*sin (angle p t) = 2*(p/100)*den p t := by
    rw [junction hp ht,show angle p t = tilt (q p t) from rfl,sin_tilt,
      mul_comm (1+(q p t)^2),mul_assoc,mul_div_cancel₀ _ (by positivity),q]
    field_simp
  have hy : other p t * (pole p-t) * sin (tilt p) =
      (101/100*(pole p-t)+1/10000)*(2*p) := by
    rw [signed hp ht,sin_tilt,mul_comm (1+p^2),mul_assoc,mul_div_cancel₀ _ (by positivity)]
  apply mul_right_cancel₀ (hp.away ht)
  unfold den at he
  linarith only [he,hy]

theorem vertical (hp : Small p) (ht : t ∈ range p j) :
    (t-other p t)*cos (angle p t) + other p t * cos (tilt p) - t = -depth p := by
  have hd : 0 < den p t := lt_of_lt_of_le (by norm_num) (den_range hp ht).1
  have he : (other p t-t)*(pole p-t)*(1-cos (angle p t)) = 2*(p/100)^2 := by
    rw [junction hp ht,show angle p t = tilt (q p t) from rfl,cos_tilt,
      mul_comm (1+(q p t)^2),mul_assoc,mul_div_cancel₀ _ (by positivity),q]
    field_simp
  have hy : other p t * (pole p-t) * (1-cos (tilt p)) =
      (101/100*(pole p-t)+1/10000)*(2*p^2) := by
    rw [signed hp ht,cos_tilt,mul_comm (1+p^2),mul_assoc,mul_div_cancel₀ _ (by positivity)]
  apply mul_right_cancel₀ (hp.away ht)
  unfold depth
  linarith only [he,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
