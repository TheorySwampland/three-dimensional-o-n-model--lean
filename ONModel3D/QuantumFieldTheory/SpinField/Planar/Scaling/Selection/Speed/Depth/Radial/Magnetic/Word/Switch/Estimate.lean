module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch.Projection

/-! Sum the one-step inequalities using exactly the marginals of the observed and conditionally resampled triples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch

open Finset WordJet
open Magnetic.Word.Cross (Push)
open scoped Classical

variable {Y I J Ω : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Ω]
    {δ T K : ℝ} {d : ℕ}

variable (p q : Record Y I J)
    (f : Y × I × J → ℝ) (b : Y → ℝ) (c : Y × I → ℝ) (a : Y × J → ℝ)

theorem pushed {Ξ : Type} [Fintype Ξ] {u : Ω → ℝ} {v : Ξ → ℝ}
    {o : Ω → Ξ} {g : Ξ → ℝ}
    (h : Push u v o) (hg : size v g d ≤ K) : size u (fun x => g (o x)) d ≤ K :=
  (h (fun y => |g y|^d)).trans_le hg

structure Bound (q : Record Y I J) (f : Y × I × J → ℝ) (b : Y → ℝ)
    (c : Y × I → ℝ) (a : Y × J → ℝ) (d : ℕ) (K δ : ℝ) : Prop where
  full : size q.full f 2 ≤ K
  base : size q.base b 2 ≤ K
  fresh : size q.fresh c 2 ≤ K
  past : size q.past a 2 ≤ K
  fresh_four : size q.fresh c 4 ≤ K
  past_four : size q.past a 4 ≤ K
  rare : ∑ y, q.base y * loss d (b y)^2 ≤ δ
  determinant : ∑ x, q.full x * |f x * b x.1 - a (x.1,x.2.2) * c (x.1,x.2.1)| ≤ δ

set_option maxHeartbeats 1200000 in
theorem estimate (ht : 1 ≤ T) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hp : Shield.mix univ p.full Prod.fst Ring.swap δ)
    (hq : Shield.mix univ q.full Prod.fst Ring.swap δ)
    (h : Bound q f b c a d K δ)
    (he : error p.fresh q.fresh c ≤ δ)
    (hb : error p.base q.base b ≤ δ) :
    error p.full q.full f ≤ error p.past q.past a + 24*(T*δ+T⁻¹*K) := by
  have ht' := zero_lt_one.trans_le ht
  have hi := replacement (a := fun x => a (x.1,x.2.2)) (b := fun x => b x.1)
    (c := fun x => c (x.1,x.2.1)) (d := d)
    ht' q.nonneg (q.adjoin_nonneg q) (q.adjoin_nonneg p) h.determinant
    (q.separation hq) ((Record.local_error p q b c).trans (add_le_add he hb))
    h.full (pushed q.push_past h.past_four) (pushed (Record.keep q q) h.past_four)
    (pushed (Record.keep p q) h.past) (pushed (Record.keep p q) h.past_four)
    (pushed q.push_fresh h.fresh_four) (pushed q.restore h.fresh) (pushed q.restore h.fresh_four)
    (pushed (o := Prod.fst) (Record.keep_base p q) h.base)
    ((q.push_base (fun y => loss d (b y)^2)).trans_le h.rare)
    ((Record.keep_base p q (fun y => loss d (b y)^2)).trans_le h.rare)
  have hh : error p.full q.full f ≤ (∑ x, |p.full x - p.adjoin p x|) +
      (∑ x, |p.adjoin p x - q.adjoin p x * a (x.1,x.2.2)|) +
      ∑ x, |q.full x * f x - q.adjoin p x * a (x.1,x.2.2)| := by
    rw [error,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [abs_sub_comm (q.full x * f x)]
    exact (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le ..) le_rfl)
  rw [Record.carry] at hh
  linarith only [hh,hi,p.separation hp,le_mul_of_one_le_left hδ ht,hδ,
    mul_nonneg (inv_pos.mpr ht').le hK]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch
end
