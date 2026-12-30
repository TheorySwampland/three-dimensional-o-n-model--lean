module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Sublevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A mixed inner product of two adjoint difference quotients
reduces to quotients of the original motion and two scalar terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray

open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable [CompleteSpace H] {d e : ℝ}
local notation "T" => unitRadial J l p

attribute [local instance] InnerProductSpace.complexToReal

omit [CompleteSpace H] in
theorem reverse_inner (hh : Heats J l p) (ht : 0 ≤ t) (x y : H) :
    ⟪x,reverse J l p t y⟫_ℝ = ⟪bend J l p t x,y⟫_ℝ := by
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, bend_inner hh ht]

omit [CompleteSpace H] in
theorem reverse_pair (hh : Heats J l p) (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : H) :
    ⟪reverse J l p s x,reverse J l p t y⟫_ℝ =
      ⟪bend J l p (t/(1+s)) x,bend J l p (s/(1+t)) y⟫_ℝ := by
  rw [reverse_inner hh ht, bend_reverse hh ht hs, real_inner_comm,
    reverse_inner hh (by positivity), real_inner_comm]

theorem real_diagonal (hh : Heats J l p) (hs : Levels (unitRadial J l p))
    (hx : x ∈ layer T d) (ht : 0 ≤ t) :
    ⟪bend J l p t x,x⟫_ℝ = (1+t)^(-d)*‖x‖^2 := by
  have he : ⟪bend J l p t x,x⟫_ℝ = ⟪part T d (bend J l p t x),x⟫_ℝ := by
    rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, part_inner hx]
  rw [he, bend_part_self hh hs hx ht, real_inner_smul_left, real_inner_self_eq_norm_sq]

def quotient (A : ℝ → H →L[ℂ] H) (x : H) (t : ℝ) : H :=
  t⁻¹ • (A t x - x)

def remainder (d s t : ℝ) : ℝ :=
  (1+t)^(-d)*(((1+s*t/(1+s+t))^d-1)/(s*t/(1+s+t)))/(1+s+t)

private theorem remainder_eq (d : ℝ) (hs : 0 < s) (ht : 0 < t) :
    remainder d s t = ((1+t/(1+s))^(-d)-(1+t)^(-d))/(s*t) := by
  have he : (1+t/(1+s))^(-d) = (1+t)^(-d)*(1+s*t/(1+s+t))^d := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [he, remainder]
  field_simp

theorem quotient_inner (hh : Heats J l p) (hl : Levels (unitRadial J l p))
    (hx : x ∈ layer T d) (hs : 0 < s) (ht : 0 < t) :
    ⟪quotient (reverse J l p) x s,quotient (reverse J l p) x t⟫_ℝ =
      ((1+s)⁻¹*(1+t)⁻¹) * ⟪quotient (bend J l p) x (t/(1+s)),
        quotient (bend J l p) x (s/(1+t))⟫_ℝ +
      (remainder d s t + remainder d t s)*‖x‖^2 := by
  have hmul (z : ℝ) :
      (1+s)⁻¹*(1+t)⁻¹*((t/(1+s))⁻¹*((s/(1+t))⁻¹*z)) = s⁻¹*(t⁻¹*z) := by
    field_simp
  unfold quotient
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hmul]
  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [reverse_pair hh hs.le ht.le, real_inner_comm x (reverse J l p s x),
    reverse_inner hh hs.le, reverse_inner hh ht.le, real_diagonal hh hl hx hs.le,
    real_diagonal hh hl hx ht.le, real_diagonal hh hl hx (by positivity),
    real_inner_comm (bend J l p _ x) x, real_diagonal hh hl hx (by positivity),
    remainder_eq d hs ht, remainder_eq d ht hs]
  ring

/-- A joint mixed limit gives convergence in norm, with the exact limiting norm. -/
theorem limit_of_inner {f : ℝ → H} {c : ℝ}
    (hf : Tendsto (fun q : ℝ × ℝ => ⟪f q.1,f q.2⟫_ℝ)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 c)) :
    ∃ y, Tendsto f (𝓝[>] 0) (𝓝 y) ∧ ‖y‖^2 = c := by
  have hd : Tendsto (fun t => ‖f t‖^2) (𝓝[>] 0) (𝓝 c) := by
    simpa only [Function.comp_def, id_eq, real_inner_self_eq_norm_sq] using
      hf.comp (tendsto_id.prodMk tendsto_id)
  have h : Tendsto (fun q : ℝ × ℝ => ‖f q.1 - f q.2‖^2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 0) := by
    have hz := ((hd.comp tendsto_fst).sub (hf.const_mul 2)).add (hd.comp tendsto_snd)
    rw [show c-2*c+c = 0 by ring] at hz
    simpa only [Function.comp_def, norm_sub_sq_real] using! hz
  have hc : Cauchy ((𝓝[>] (0:ℝ)).map f) := by
    rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero]
    simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt
  obtain ⟨y,hy⟩ := cauchy_map_iff_exists_tendsto.mp hc
  exact ⟨y,hy,tendsto_nhds_unique (hy.norm.pow 2) hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray
end
