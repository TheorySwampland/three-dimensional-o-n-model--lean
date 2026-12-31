module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Source
import IsingI.Barrier.GKS

/-! Increasing any amplitude can only lower the step price. Including
both endpoint costs makes this true even at sites of amplitude zero.
Truncation controls products without dividing by a spin component. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion

open Stiffness PhaseDiagram

variable {t β a b : ℝ}

theorem clip_anti (t : ℝ) : Antitone (clip t) :=
  fun _ _ h => neg_le_neg (Real.log_le_log (lt_max_of_lt_right (Real.exp_pos _))
    (max_le_max h le_rfl))

theorem clip_mul (ht : 0 ≤ t) (ha : a ≤ 1) (hb : b ≤ 1) :
    clip t (a*b) ≤ clip t a + clip t b := by
  let u := Real.exp (-t)
  have hu : 0 < u := Real.exp_pos _
  have h₁ : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he : max a u * max b u ≤ max (a*b) u := by
    rcases le_total a u with h|h
    · rw [max_eq_right h]
      exact (mul_le_of_le_one_right hu.le (max_le hb h₁)).trans (le_max_right ..)
    rcases le_total b u with h'|h'
    · rw [max_eq_right h']
      exact (mul_le_of_le_one_left hu.le (max_le ha h₁)).trans (le_max_right ..)
    rw [max_eq_left h,max_eq_left h']
    exact le_max_left ..
  have hp : 0 < max a u := lt_max_of_lt_right hu
  have hq : 0 < max b u := lt_max_of_lt_right hu
  have hh := Real.log_le_log (mul_pos hp hq) he
  rw [Real.log_mul hp.ne' hq.ne'] at hh
  exact (neg_le_neg hh).trans_eq (neg_add ..)

theorem clip_transfer {m v g : ℝ} (ht : 0 ≤ t) (hm : m ≤ 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (hg : g ≤ 1)
    (h : m*a*b*g ≤ v) : clip t v - clip t m ≤ clip t g + clip t a + clip t b := by
  have h₁ := clip_mul ht hm ha.2
  have hm' := (mul_le_of_le_one_left ha.1 hm).trans ha.2
  have h₂ := clip_mul ht hm' hb.2
  have h₃ := (clip_anti t h).trans (clip_mul ht
    ((mul_le_of_le_one_left hb.1 hm').trans hb.2) hg)
  linarith only [h₁,h₂,h₃]

theorem freeBox_mono_amplitude {a b : Site → ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) (hab : a ≤ b)
    (Λ : Finset Site) (x y : Site) : Stem.freeBox β Λ a x y ≤ Stem.freeBox β Λ b x y := by
  unfold Stem.freeBox
  split
  · apply IsingI.Barrier.correlation_mono_coupling (Local.pairs_nonneg (Frozen.bond_nonneg hβ ha))
    intro i j
    refine Finset.sum_le_sum fun e _ => ?_
    split
    · exact mul_le_mul_of_nonneg_left (mul_le_mul (hab _) (hab _) (ha _) ((ha _).trans (hab _))) hβ
    exact le_rfl
  exact le_rfl

theorem bill_anti {a b : Site → ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) (hab : a ≤ b)
    (t : ℝ) (n d : ℕ) (k : Fin 3) : bill β t n d k b ≤ bill β t n d k a := by
  refine Finset.sum_le_sum fun x _ => add_le_add (add_le_add ?_ (clip_anti t (hab x)))
    (clip_anti t (hab _))
  exact clip_anti t (freeBox_mono_amplitude hβ ha hab _ _ _)

variable {I : Type} [AddCommGroup I]

theorem excess_anti (hβ : 0 ≤ β) (t : ℝ) (n d : ℕ) (k : Fin 3) (p : Site →+ I) (i : I)
    (w : ℝ) : AntitoneOn (excess β t n d k p i w) (Set.Icc 0 1) := by
  intro a ha b _ h
  exact max_le_max (sub_le_sub (bill_anti hβ (a := read p i a)
    (b := read p i b) (fun _ => ha.1 _) (fun _ => h _) t n d k) le_rfl) le_rfl

theorem continuous_excess (β t : ℝ) (n d : ℕ) (k : Fin 3) (p : Site →+ I) (i : I) (w : ℝ) :
    Continuous (excess β t n d k p i w) :=
  (((continuous_bill β t n d k).comp (continuous_read p i)).sub continuous_const).max continuous_const

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion
