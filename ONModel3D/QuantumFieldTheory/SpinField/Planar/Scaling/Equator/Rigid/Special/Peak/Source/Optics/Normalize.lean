module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Source
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A conformal transformation acts on each of the two
insertions even after normalizing and subtracting the
one-point functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open Decay (Mask perforate)
open Mixed (Symbol Table)
open Stress.Fixed Critical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {t : ℕ → ℝ} {X : ℕ → Observable} {A : Table u ν t X}
    {d : ℝ} {g : Point 2 → Point 2} {k f j : Point 2 → ℝ}
    {x y : Point 2} {a b a' b' : Mask}

namespace Conformal

theorem value (h : Conformal A d g k f j) {m : ℕ} (v : Fin m → Symbol) (hm : m ≤ 2)
    {z w : Config 2 m} (hw : ∀ i, w i = g (z i)) (hz : ∀ i, 0 < k (z i))
    {F J : Point 2 → ℝ} (hs : ∀ q, 0 < k q → J (g q) = k q ^ (-d) * F q)
    (hf : Valid z F) (hj : Valid w J) :
    Cloud.value A v z F = Cloud.scales d k v z * Cloud.value A v w J := by
  have he : w = g ∘ z := funext hw
  subst w
  have hr : Cloud.rank v ≤ 2 :=
    (Finset.card_filter_le _ _).trans ((Finset.card_univ.trans (Fintype.card_fin _)).le.trans hm)
  obtain ⟨_,_,hF⟩ := hf
  obtain ⟨_,_,hJ⟩ := hj
  exact Decay.value_scales A v h.acts hr h.chart hz hs hF hJ

theorem partition (h : Conformal A d g k f j) :
    Cloud.partition A f = Cloud.partition A j := by
  simpa only [Cloud.partition,Cloud.scales,Fin.prod_univ_zero,one_mul] using
    h.value Fin.elim0 (by decide) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      h.source h.left.empty h.right.empty

theorem ratio (h : Conformal A d g k f j) {m : ℕ} (v : Fin m → Symbol) (hm : m ≤ 2)
    {z w : Config 2 m} (hw : ∀ i, w i = g (z i)) (hz : ∀ i, 0 < k (z i))
    {a b : Fin m → Mask} (ha : ∀ i, Related g k (z i) (a i) (b i))
    (hf : Valid z (perforate z a f)) (hj : Valid w (perforate w b j)) :
    Cloud.normalized A v z f (perforate z a f) =
      Cloud.scales d k v z * Cloud.normalized A v w j (perforate w b j) := by
  rw [Cloud.normalized,Cloud.normalized,h.partition,← mul_div_assoc]
  refine congrArg (· / _) (h.value v hm hw hz ?_ hf hj)
  intro q hq
  simp only [perforate,h.source q hq,mul_assoc]
  exact congrArg (k q ^ (-d) * ·) (congrArg (f q * ·) (Finset.prod_congr rfl fun i _ => by
    rw [hw,(ha i).aligned _ hq]))

theorem one (h : Conformal A d g k f j) (hx : 0 < k x)
    (ha : Related g k x a a') (v : Symbol) :
    Decay.one A f v x a = k x ^ Cloud.dimension d v * Decay.one A j v (g x) a' := by
  have he := h.ratio ![v] (by decide) (z := ![x]) (w := ![g x]) (a := ![a]) (b := ![a'])
    (by intro i; fin_cases i; rfl) (by intro i; fin_cases i; exact hx)
    (by intro i; fin_cases i; exact ha) (h.left.single _ ha.left) (h.right.single _ ha.right)
  simpa only [Cloud.scales,Fin.prod_univ_one,Matrix.cons_val_zero,Decay.one] using he

theorem joint (h : Conformal A d g k f j) (hx : 0 < k x) (hy : 0 < k y) (hxy : x ≠ y)
    (ha : Related g k x a a') (hb : Related g k y b b') (v l : Symbol) :
    Decay.jointValue A f v l x y a b = k x ^ Cloud.dimension d v * k y ^ Cloud.dimension d l *
      Decay.jointValue A j v l (g x) (g y) a' b' := by
  have hne : g x ≠ g y := fun he => hxy (h.chart.injective hx hy he)
  have he := h.ratio ![v,l] (by decide) (z := ![x,y]) (w := ![g x,g y])
    (a := ![a,b]) (b := ![a',b']) (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i; exact hx; exact hy)
    (by intro i; fin_cases i; exact ha; exact hb) (h.left.double hxy ha.left hb.left)
    (h.right.double hne ha.right hb.right)
  simp only [Cloud.scales,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at he
  rw [Decay.jointValue,Decay.jointValue,h.one hx ha,h.one hy hb,Decay.two,he,Decay.two]
  ring

end Conformal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics
end
