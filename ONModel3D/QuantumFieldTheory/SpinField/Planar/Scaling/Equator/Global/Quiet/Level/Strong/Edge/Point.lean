module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Shoulder
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On either side of the reading find a point where the local
circle meets the chosen measurement circle. The transverse position
has a fixed margin to the vertical edges of the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge

open Set Real Metric
open scoped ComplexConjugate

variable {c z w : ℂ} {u : Circle} {s e t : ℝ} {N : Set ℂ}

def point (c : ℂ) (u : Circle) (s e t : ℝ) :=
  locate c u ⟨e * √((15*s)^2-t^2),t⟩

theorem continuous_point (c : ℂ) (u : Circle) (s e : ℝ) : Continuous (point c u s e) := by
  unfold point
  apply (locate_continuous c u).comp
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

theorem abs_sq (he : |e| = 1) : e^2 = 1 := by rw [← sq_abs,he,one_pow]

theorem point_re (c : ℂ) (u : Circle) (s : ℝ) (he : |e| = 1) (t : ℝ) :
    e * (coord c u (point c u s e t)).re = √((15*s)^2-t^2) := by
  rw [point,coord_locate]
  change e * (e * _) = _
  rw [← mul_assoc,← sq,abs_sq he,one_mul]

theorem point_im (c : ℂ) (u : Circle) (s e t : ℝ) :
    (coord c u (point c u s e t)).im = t := by rw [point,coord_locate]

structure Inner (c : ℂ) (u : Circle) (s e : ℝ) (z : ℂ) : Prop where
  x : e*(coord c u z).re ∈ Ioo (14*s) (16*s)
  y : |(coord c u z).im| ≤ 2*s

theorem Inner.band (h : Inner c u s e z) : z ∈ Edge.band c u s e := by
  obtain ⟨⟨hl,hu⟩,hy⟩ := h
  exact ⟨⟨by linarith only [hl,hu],by linarith only [hl,hu]⟩,by linarith only [hl,hu,hy]⟩

theorem point_inner (c : ℂ) (u : Circle) (hs : 0 < s) (he : |e| = 1)
    (ht : t ∈ Icc (-(2*s)) (2*s)) : Inner c u s e (point c u s e t) := by
  refine ⟨?_,by rw [point_im]; exact abs_le.mpr ht⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) 2
  rw [sq_abs] at h
  rw [point_re c u _ he]
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by linarith only [h,sq_pos_of_pos hs])
  rw [Real.sqrt_lt' (by positivity)]
  linarith only [sq_nonneg t,sq_pos_of_pos hs]

theorem point_dist (c : ℂ) (u : Circle) (hs : 0 < s) (he : |e| = 1)
    (ht : t ∈ Icc (-(2*s)) (2*s)) :
    dist (point c u s e t) c = 15*s := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) 2
  rw [sq_abs] at h
  have hh : 0 ≤ (15*s)^2-t^2 := by linarith only [h,sq_nonneg s]
  rw [point,dist_locate,← sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 15*s),
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  change (e * √((15*s)^2-t^2))*(e * √((15*s)^2-t^2)) + t*t = _
  rw [← sq,mul_pow,abs_sq he,Real.sq_sqrt hh,one_mul,← sq,sub_add_cancel]

theorem Shoulder.point_exists (h : Shoulder N c u s e) (hs : 0 < s) (he : |e| = 1) :
    ∃ z, Inner c u s e z ∧ dist z c = 15*s ∧ dist z h.center = h.radius := by
  let f := fun t => dist (point c u s e t) h.center
  have hf : Continuous f := (continuous_point c u s e).dist continuous_const
  have hl : -(2*s) ≤ 2*s := by linarith only [hs]
  have h₁ := (point_inner c u hs he ⟨le_rfl,hl⟩).band
  have h₂ := (point_inner c u hs he ⟨hl,le_rfl⟩).band
  have hi : h.radius ∈ f '' Icc (-(2*s)) (2*s) := by
    rcases h.across with h'|h'
    · exact intermediate_value_Icc hl hf.continuousOn
        ⟨h'.1 _ h₁ (point_im ..),h'.2 _ h₂ (point_im ..)⟩
    exact intermediate_value_Icc' hl hf.continuousOn
      ⟨h'.1 _ h₂ (by rw [point_im,neg_neg]),h'.2 _ h₁ (point_im ..)⟩
  obtain ⟨t,ht,hf'⟩ := hi
  exact ⟨point c u s e t,point_inner c u hs he ht,point_dist c u hs he ht,hf'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge
end
