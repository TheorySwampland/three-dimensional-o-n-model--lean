module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Add the two end pieces in order. The price of one more
step is uniform in the amount already added on the other side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join Apart)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {T d C : ℝ}

local notation "𝓜" => planeNet G.net


variable [TopologicalSpace.SeparableSpace H]
    {q : ℝ}

theorem iterate_steps (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ)
    (hx : Vacuum x) (hC : 0 ≤ C)
    (hh : Edge.Measures x (planeNet G.net) 1000000 b (1/100000) 2 C)
    (hp : p ∈ Chord.small) (he : |e| = 1) (ha : 0 ≤ a)
    (hq : q ∈ Ioc (0:ℝ) p) (hb : q ≤ 2000000*b) (n : ℕ) :
    score x 𝓜 p t e a (p-remainder q n) ≤
      score x 𝓜 p t e a (p-q) + ENNReal.ofReal ((n:ℝ)*C) := by
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
    have hi := rem_le hq.1.le n
    obtain ⟨s,step,hs⟩ := advance_step (q := remainder q n) hp he ha t ⟨rem_pos hq.1 n,hi.trans hq.2⟩
      (hi.trans hb)
    rw [rem_succ,Nat.cast_succ,add_mul,one_mul,ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hC) hC,
      ← add_assoc]
    exact (step.cost m hr hx hh hs).trans (add_le_add ih le_rfl)

theorem one_side (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ)
    (hx : Vacuum x) (hC : 0 ≤ C)
    (hh : Edge.Measures x (planeNet G.net) 1000000 b (1/100000) 2 C)
    (hp : p ∈ Chord.small) (he : |e| = 1) (ha : 0 ≤ a)
    (hq : q ∈ Ioc (0:ℝ) p) (hb : q ≤ 2000000*b) (hs : 1 ≤ s) (ht : hole p s ≤ t) :
    score x 𝓜 p t e a p ≤ score x 𝓜 p t e a (p-q) +
      ENNReal.ofReal ((2*10^20)*s^16*C) := by
  obtain ⟨hu,hb',ht'⟩ := final_size hs hq hb ht
  obtain ⟨d,step,hd⟩ := last_step hp he ha hu hb' ht'
  refine (step.cost m hr hx hh hd).trans ((add_le_add
    (iterate_steps (t := t) m hr hx hC hh hp he ha hq hb (count s)) le_rfl).trans ?_)
  rw [add_assoc,← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hC) hC]
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right (count_le hs) hC

theorem both_sides (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ)
    (hx : Vacuum x) (hC : 0 ≤ C)
    (hh : Edge.Measures x (planeNet G.net) 1000000 b (1/100000) 2 C)
    (hp : p ∈ Chord.small) (ha : a ∈ Ico (0:ℝ) p)
    (hb : p-a ≤ 2000000*b) (hs : 1 ≤ s) (ht : hole p s ≤ t) :
    score x 𝓜 p t 1 p p ≤ score x 𝓜 p t 1 a a +
      ENNReal.ofReal ((4*10^20)*s^16*C) := by
  have hq : p-a ∈ Ioc (0:ℝ) p := ⟨sub_pos.mpr ha.2,sub_le_self _ ha.1⟩
  have hl := one_side m hr hx hC hh hp abs_one ha.1 hq hb hs ht
  have hu := one_side m hr hx hC hh hp (by norm_num : |(-1:ℝ)| = 1) hp.1.le hq hb hs ht
  rw [sub_sub_cancel] at hl hu
  have hsw (a r : ℝ) : score x 𝓜 p t (-1) a r = score x 𝓜 p t 1 r a := by
    rw [score,score,shown_swap]
  rw [hsw,hsw] at hu
  refine hu.trans ((add_le_add hl le_rfl).trans ?_)
  rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show (2*10^20)*s^16*C+(2*10^20)*s^16*C = (4*10^20)*s^16*C by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
