module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Piece
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A geometric progression of horizontal cuts. The step frames can
be selected independently to avoid changes of supporting circle. Only
the number of steps contributes a logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Real Set
open Strong.Edge (Shoulder)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

structure Route (D : Set ℂ) (r l g : ℝ) : Prop where
  first : Nonempty (Shoulder D (r:ℂ) 1 (r/10000) (-1))
  middle : ∀ t ∈ Ioc 0 (r-r/10000), ∃ a ∈ Icc (t/10^12) (t/10^6),
    Nonempty (Shoulder D (t:ℂ) 1 a (-1)) ∧ Nonempty (Shoulder (swing D l) (t:ℂ) 1 a 1)
  last : ∀ t ∈ Ioc 0 (g/100), ∀ e : ℝ, |e| = 1 → Nonempty (Shoulder (swing D l) 0 1 t e)

variable {D W : Set ℂ} {r l s g t a C : ℝ}

def ratio := (1:ℝ)-1/10^12

def position (r : ℝ) (n : ℕ) := ratio^n*(r-r/10000)

def count (g : ℝ) := ⌈10^12*log (100/g)⌉₊

theorem position_zero (r : ℝ) : position r 0 = r-r/10000 := by simp [position]

theorem position_succ (r : ℝ) (n : ℕ) :
    position r (n+1) = position r n - position r n / 10^12 := by
  rw [position,position,pow_succ,ratio]
  ring

theorem position_mem (hr : 0 < r) (n : ℕ) :
    position r n ∈ Ioc 0 (r-r/10000) := by
  have hp : 0 < r-r/10000 := by linarith only [hr]
  have hh : ratio ∈ Ioo (0:ℝ) 1 := by norm_num [ratio]
  exact ⟨mul_pos (pow_pos hh.1 _) hp,mul_le_of_le_one_left hp.le (pow_le_one₀ hh.1.le hh.2.le)⟩

theorem position_small (hr : r ∈ Ioc (0:ℝ) (1/1000)) (hg : 0 < g) :
    position r (count g) ∈ Ioc 0 (g/100) := by
  have hh : ratio ≤ exp (-1/10^12) := by
    unfold ratio
    linarith only [Real.add_one_le_exp (-1/10^12)]
  have he := pow_le_pow_left₀ (by norm_num [ratio] : 0 ≤ ratio) hh (count g)
  rw [← exp_natCast_mul] at he
  have hn : 10^12*log (100/g) ≤ (count g:ℝ) := Nat.le_ceil _
  have hm : (count g:ℝ) * (-1/10^12) ≤ -log (100/g) := by linarith only [hn]
  have ht := he.trans (exp_le_exp.mpr hm)
  rw [exp_neg,exp_log (by positivity),inv_div] at ht
  have hp : 0 ≤ ratio := by norm_num [ratio]
  exact ⟨(position_mem hr.1 _).1,(mul_le_of_le_one_right (pow_nonneg hp _)
    (show r-r/10000 ≤ 1 by linarith only [hr.1,hr.2])).trans ht⟩

theorem count_le (hg : g ∈ Ioc (0:ℝ) 1) :
    (count g:ℝ)+2 ≤ 10^15*log (exp 1/g) := by
  have hp := hg.1
  have hl : 0 ≤ log (100/g) := log_nonneg ((le_div_iff₀ hp).mpr
    (by linarith only [hg.2]))
  have hi : (count g:ℝ) < 10^12*log (100/g)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [log_div (by norm_num) hp.ne'] at hi
  rw [log_div (exp_pos _).ne' hp.ne',log_exp]
  linarith only [hi,log_nonpos hp.le hg.2,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

namespace Strip

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H}

variable (p : Strip D W r l s g) (h : Route D r l g) (m : Seamless (planeNet G.net))
    (hr : Corner.Rotations G ξ) (v : Vacuum x)
    (hd : Seam (planeNet G.net) (frontier D)) (hw : Seam (planeNet G.net) (frontier W))
    (hu : Seam (planeNet G.net) (frontier (sector D r l))) (hc : Uniform x (planeNet G.net) C)

include p h m hr v hd hw hu hc

theorem pay_end :
    chargeAt x ((fun t : ℝ => planeNet G.net (strip D W r l t)) r) ((fun t : ℝ => planeNet G.net (strip D W r l t)) (position r 0)) (planeNet G.net (watch D W (cone s g) r l)) ≤ ENNReal.ofReal C := by
  have hp := p.size.1
  obtain ⟨g',hg⟩ := p.end_pair rfl h.first
  rw [position_zero]
  refine hc.chart_step (U := strip D W r l (r-r/10000)) (Z := planeNet G.net (watch D W (cone s g) r l)) m v g' hg ?_ ?_ (strip_rim m hr hd hw hu r)
    (p.strip_open _) (strip_anti _ _ _ _ (by linarith only [hp]))
    (by rw [show 24*(r/10000)/4 = 6*(r/10000) by ring]; exact p.short_step (a := r/10000) (b := r-r/10000) hp (by linarith only [hp]) le_rfl)
    (m.planar.locality (far _))
    (m.planar.locality (p.right_frame (a := 24*(r/10000)) (t := r) ⟨hp,le_rfl⟩ (by linarith only [hp])))
  · rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
    linarith only [p.size.2]
  linarith only [p.size.2]

theorem pay_step (n : ℕ) :
    chargeAt x ((fun t : ℝ => planeNet G.net (strip D W r l t)) (position r n)) ((fun t : ℝ => planeNet G.net (strip D W r l t)) (position r (n+1))) (planeNet G.net (watch D W (cone s g) r l)) ≤ ENNReal.ofReal C := by
  have ht := position_mem p.size.1 n
  obtain ⟨a,ha,h₁,h₂⟩ := h.middle _ ht
  have hi := p.interior_sides ht ha h₁ h₂
  rw [position_succ]
  refine hc.step (U := strip D W r l (position r n-position r n/10^12)) (Z := planeNet G.net (watch D W (cone s g) r l)) m v hi ?_ ?_ (strip_rim m hr hd hw hu _)
    (p.strip_open _) (strip_anti _ _ _ _ (by linarith only [ht.1]))
    (p.short_step (a := a) (b := position r n-position r n/10^12) ht.1 ha.1 (by linarith only [ha.1])) (m.planar.locality (far _))
    (m.planar.locality (p.right_frame (a := 24*a) (t := position r n) ⟨ht.1,by linarith only [ht.2,p.size.1]⟩
      (by linarith only [ha.2,ht.1])))
  · rw [Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    linarith only [ht.2,p.size.2]
  linarith only [ht.2,p.size.2,ha.2]

theorem pay_last (ht : t ∈ Ioc 0 (g/100)) :
    chargeAt x ((fun t : ℝ => planeNet G.net (strip D W r l t)) t) ((fun t : ℝ => planeNet G.net (strip D W r l t)) 0) (planeNet G.net (watch D W (cone s g) r l)) ≤ ENNReal.ofReal C := by
  have hi := p.last_sides ht (h.last _ ht)
  exact hc.step (U := strip D W r l 0) (Z := planeNet G.net (watch D W (cone s g) r l)) m v hi (by norm_num) (by linarith only [ht.2,p.inside,p.small,p.size.2])
    (strip_rim m hr hd hw hu _) (p.strip_open _) (strip_anti _ _ _ _ ht.1.le)
    (p.last_step ht.1) (m.planar.locality (far _))
    (m.planar.locality (p.last_frame (a := 24*t) (by linarith only [ht.1,ht.2])))

theorem cost (hC : 0 ≤ C) :
    sweepCost x (planeNet G.net) D W (cone s g) r l ≤ ENNReal.ofReal ((10^15 * log (exp 1/g))*C) := by
  let n := count g
  have hm : Antitone (fun t : ℝ => planeNet G.net (strip D W r l t)) := fun _ _ h => m.planar.isotone (strip_anti _ _ _ _ h)
  have hn := position_small p.size p.positive
  have hp := (position_mem p.size.1 0).2
  have ht := (position_mem p.size.1 0).1
  have hi : ∀ j < n,
      planeNet G.net (strip D W r l (position r j)) ≤ planeNet G.net (strip D W r l (position r (j+1))) := fun j _ =>
    hm (by rw [position_succ]; linarith only [(position_mem p.size.1 j).1])
  have hj := monotone_nat_of_le_succ (f := fun j => planeNet G.net (strip D W r l (position r j))) fun j =>
    hm (by rw [position_succ]; linarith only [(position_mem p.size.1 j).1])
  unfold sweepCost
  rw [← strip_end,← p.start]
  have ha : Apart (planeNet G.net (strip D W r l 0)) (planeNet G.net (watch D W (cone s g) r l)) :=
    m.planar.locality (far (D := D) (W := W) (r := r) (l := l) (s := s) (g := g) 0)
  refine (chargeAt_subadditive v.unit ha (hm (show position r 0 ≤ r by
    linarith only [hp,p.size.1])) (hm ht.le)).trans ?_
  refine (add_le_add
      (p.pay_end h m hr v hd hw hu hc)
      ((chargeAt_subadditive v.unit ha (hj (Nat.zero_le n)) (hm hn.1.le)).trans
        (add_le_add ((Tip.partition (n := n) (Y := planeNet G.net (watch D W (cone s g) r l))
          (P := fun j => planeNet G.net (strip D W r l (position r j))) v
          (m.planar.locality (far _)) hi).trans (Finset.sum_le_sum fun j _ =>
            p.pay_step h m hr v hd hw hu hc j))
          (p.pay_last h m hr v hd hw hu hc hn)))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) hC,
    ← ENNReal.ofReal_add hC (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh := count_le (show g ∈ Ioc (0:ℝ) 1 from
    ⟨p.positive,by linarith only [p.inside,p.small,p.size.2]⟩)
  unfold n
  linarith only [mul_le_mul_of_nonneg_right hh hC]

end Strip
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
