module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Forward.Test
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The single and double masked readings have expansions at the zero end of the segment. Each test only uses guards outside the unmasked support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}
open Stress.Fixed
open Expansion (Family connected affine_blank remove remove_two apart avoids compact)
open Price (bundle)

structure Post (F : Frame) {B : ℝ} (P : Pricing F.ν B) (d : ℝ) (z : Site)
    (X : Family) (M : ℝ) : Prop where
  cut : ∃ r ≤ d, F.Ready P r ∧ ∃ q : Hole, F.Fits q r ∧ q.x = z ∧
    X = (fun f => F.mask r z f q.value) ∧ M = P.A*q.charge

variable {X Y : Family} {j : Site}

theorem Post.posted (h : Post F P d z X M) : Expansion.Posted F P d z X M := by
  obtain ⟨r,hr,hw,q,hq,rfl,rfl,rfl⟩ := h.cut
  exact ⟨r,hr,hw,.cut q hq⟩

theorem Window.mass (h : Window F P f g M) :
    Series (turn P M + turn P M) (fun t => F.mass (affine f g t)) := by
  have ht := h.test (q := Fin.elim0) (s := (Finset.univ : Finset (Fin 0)))
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [show bundle Fin.elim0 Finset.univ 1 = 1 by funext σ; simp [bundle]] at ht
  simp only [Finset.univ_eq_empty,Finset.prod_empty,one_mul] at ht
  simpa only [Expansion.raw,Pi.one_apply,one_mul,Frame.mass] using ht.series h.smooth
    h.base.toCompactSource h.direction.toCompactSource (.of_continuous continuous_const)

theorem Post.single (hx : Post F P d z X N) (h : Window F P f g M) :
    Series (N*turn P M + N*turn P M) (fun t => Expansion.raw F (affine f g t) (X (affine f g t))) := by
  obtain ⟨r,_,hr,q,hq,rfl,rfl,rfl⟩ := hx.cut
  have hh := h.blank r q.x
  have ht := hh.test (q := fun _ : Unit => q) (s := {()})
    (fun _ _ => avoids hq hr.positive _ _) (fun _ _ _ _ he => (he (Subsingleton.elim ..)).elim)
  rw [show bundle (fun _ : Unit => q) {()} 1 = q.value by funext σ; simp [bundle],
    Finset.prod_singleton] at ht
  refine (ht.series h.smooth hh.base.toCompactSource hh.direction.toCompactSource
    q.value_bounded).congr fun t _ => ?_
  rw [affine_blank,remove h.smooth (compact h.base.toCompactSource h.direction.toCompactSource t)]

theorem Post.joint (hx : Post F P d j X N) (hy : Post F P d z Y C) (h : Window F P f g M)
    (hd : 20*d ≤ dist (F.position j) (F.position z)) :
    Series (N*C*turn P M + N*C*turn P M)
      (fun t => Expansion.raw F (affine f g t) (X (affine f g t) * Y (affine f g t))) := by
  obtain ⟨r,hr',hr,q,hq,rfl,rfl,rfl⟩ := hx.cut
  obtain ⟨s,hs',hs,b,hb,rfl,rfl,rfl⟩ := hy.cut
  have hd' : 10*(r+s) ≤ dist (F.position q.x) (F.position b.x) := by
    linarith only [hr',hs',hd]
  have h₁ := hs.large.trans
    (mul_le_mul_of_nonneg_right (hs.radius.trans hs.room) (exp_pos _).le)
  have he := (apart hq h.smooth hd' h₁ hr.positive).symm.mono_right (hb.inside h.smooth)
  have hg := (h.blank r q.x).blank s b.x
  have ht := hg.test (q := ![q,b]) (s := Finset.univ)
    (by intro i _; fin_cases i
        · exact (avoids hq hr.positive _ _).blank _ _
        · exact avoids hb hs.positive _ _)
    (by intro i _ j _ hij; fin_cases i <;> fin_cases j <;> simp [he,he.symm] at hij ⊢)
  rw [show bundle ![q,b] Finset.univ 1 = q.value*b.value by
    funext σ; simp [bundle,Fin.prod_univ_two]] at ht
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at ht
  refine (ht.series h.smooth hg.base.toCompactSource hg.direction.toCompactSource
    (q.value_bounded.mul b.value_bounded)).congr fun t _ => ?_
  rw [affine_blank,affine_blank,remove_two h.smooth
    (compact h.base.toCompactSource h.direction.toCompactSource t)
    hr.positive hs.positive (by linarith only [hr.positive,hs.positive,hd'])]

theorem Post.series (hx : Post F P d j X N) (hy : Post F P d z Y C) (h : Window F P f g M)
    (hd : 20*d ≤ dist (F.position j) (F.position z)) :
    Series (8*N*C*(turn P M)^2) (fun t => connected F (affine f g (t/2))
      (X (affine f g (t/2))) (Y (affine f g (t/2)))) := by
  have ht := ((hx.joint hy h hd).product h.mass).sub ((hx.single h).product (hy.single h))
  exact ht.mono (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
