module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Trail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact correction of the main letter for a noisy copy. The excess over a
reference law can be reduced by any positive factor below one. A second,
independent noise makes every auxiliary channel strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset
open Recovery.Layer.Match
open Recovery.Layer.Match.Normalize (bounded)
open Ladder (Level)
open UniqueCFT.Report (Law)
open scoped Classical

variable {F B Z C : Type} [Fintype B] [Fintype Z] [Fintype C] {s t : ℝ}

/-- Increase the difference from the reference law by the factor 1+s. -/
def tilt (p U : Law B) (hs : 0 ≤ s) (hp : ∀ b, s < p.mass b) : Law B where
  mass b := (1+s)*p.mass b - s*U.mass b
  positive b := by
    have ha := mul_le_mul_of_nonneg_left (U.le_one b) hs
    have hb := mul_nonneg hs (p.positive b).le
    linarith only [hp b,ha,hb]
  total := by
    rw [sum_sub_distrib,← mul_sum,← mul_sum,p.total,U.total]
    ring

/-- With probability (s-t)/(1+s), replace the letter by a fresh one. -/
def copy (U : Law B) (ht : 0 ≤ t) (h : t < s) (b : B) : Law B where
  mass c := ((if b = c then 1+t else 0) + (s-t)*U.mass c)/(1+s)
  positive c := by
    have hs := ht.trans_lt h
    have hp := U.positive c
    have hd := sub_pos.mpr h
    split_ifs <;> positivity
  total := by
    have hs := ht.trans_lt h
    rw [← sum_div,sum_add_distrib,← mul_sum,U.total]
    simp only [sum_ite_eq,mem_univ,ite_true,mul_one]
    rw [div_eq_iff (by positivity : (1+s:ℝ) ≠ 0)]
    ring

theorem copy_bias {p q U : Law B} (ht : 0 ≤ t) (h : t < s)
    (hp : ∀ b, p.mass b = (1+s)*q.mass b - s*U.mass b) (b : B) :
    (p.bind (copy U ht h)).mass b = (1+t)*q.mass b - t*U.mass b := by
  have hs := ht.trans_lt h
  simp only [Law.bind_mass,Law.mean,copy,← mul_div_assoc,← sum_div,mul_add,sum_add_distrib,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,← sum_mul,p.total]
  rw [hp b,div_eq_iff (by positivity : (1+s:ℝ) ≠ 0)]
  ring

theorem bias_distance {p q U : Law B} (hs : 0 ≤ s)
    (hp : ∀ b, p.mass b = (1+s)*q.mass b - s*U.mass b) :
    Draw.variation p q ≤ 2*s := by
  have he (b : B) : |p.mass b - q.mass b| = s*|q.mass b - U.mass b| := by
    rw [hp b,show (1+s)*q.mass b - s*U.mass b - q.mass b = s*(q.mass b - U.mass b) by ring,
      abs_mul,abs_of_nonneg hs]
  simp only [Draw.variation,he,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (bounded q U) hs).trans_eq (mul_comm _ _)

/-- Give the auxiliary channel a small chance of independent replacement. -/
def damp (J : Level Z C) (V : Law C) (hs : 0 < s) (hs' : s ≤ 1) (z : Z) : Law C where
  mass c := (1-s/2)*J.prob z c + s/2*V.mass c
  positive c := add_pos_of_nonneg_of_pos
    (mul_nonneg (by linarith only [hs']) (J.nonneg z c)) (mul_pos (by positivity) (V.positive c))
  total := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,J.total,V.total]
    ring

theorem damp_distance (H H' : F → Law Z) (J : Level Z C) (V : Law C)
    (hs : 0 < s) (hs' : s ≤ 1) (w : F) :
    Draw.variation ((H' w).bind (damp J V hs hs')) (aux H J w) ≤ s + Draw.variation (H' w) (H w) := by
  refine (Draw.variation_triangle _ (aux H' J w) _).trans (add_le_add ?_ ?_)
  · have he (c : C) : |((H' w).bind (damp J V hs hs')).mass c - (aux H' J w).mass c| =
        s/2 * |V.mass c - (aux H' J w).mass c| := by
      change |(H' w).mean (fun z => (1-s/2)*J.prob z c + s/2*V.mass c) - _| = _
      rw [Law.mean_add,Law.mean_const,Law.mean_const_mul]
      change |(1-s/2)*(aux H' J w).mass c + _ - _| = _
      rw [show (1-s/2)*(aux H' J w).mass c + s/2*V.mass c - (aux H' J w).mass c =
        s/2*(V.mass c - (aux H' J w).mass c) by ring,abs_mul,abs_of_pos (by positivity : 0 < s/2)]
    simp only [Draw.variation,he,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (bounded V (aux H' J w)) (by positivity : 0 ≤ s/2)).trans_eq (by ring)
  · have he (c : C) : |(aux H' J w).mass c - (aux H J w).mass c| ≤
        ∑ z, |(H' w).mass z - (H w).mass z| * J.prob z c := by
      simp only [aux,← sum_sub_distrib,← sub_mul]
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun z _ => ?_)
      rw [abs_mul,abs_of_nonneg (J.nonneg z c)]
    refine (sum_le_sum fun c _ => he c).trans_eq ?_
    rw [sum_comm]
    simp only [← mul_sum,J.total,mul_one,Draw.variation]

theorem bind_pair (p : Law B) (q : Law Z) (K : B → Law B) (J : Z → Law C) :
    (p.pair q).bind (fun x => (K x.1).pair (J x.2)) = (p.bind K).pair (q.bind J) := by
  ext x
  exact p.pair_factor q (fun b => (K b).mass x.1) (fun z => (J z).mass x.2)

theorem bind_first (p : Law B) (q : Law Z) (K : B → Law B) :
    (p.pair q).bind (fun x => K x.1) = p.bind K := by
  ext b
  rw [Law.bind_mass,Law.pair_mean]
  simp only [Law.mean_const]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
